package novian.dotnetprove

import com.intellij.ide.trustedProjects.TrustedProjects
import com.intellij.openapi.application.PathManager
import com.intellij.ide.util.PropertiesComponent
import com.intellij.openapi.Disposable
import com.intellij.openapi.application.ApplicationManager
import com.intellij.openapi.application.EDT
import com.intellij.openapi.components.Service
import com.intellij.openapi.components.service
import com.intellij.openapi.editor.Document
import com.intellij.openapi.editor.EditorFactory
import com.intellij.openapi.editor.event.*
import com.intellij.openapi.fileEditor.*
import com.intellij.openapi.project.Project
import com.intellij.openapi.startup.ProjectActivity
import com.intellij.openapi.vfs.VirtualFile
import com.intellij.openapi.vfs.VirtualFileManager
import com.intellij.openapi.vfs.newvfs.BulkFileListener
import com.intellij.openapi.vfs.newvfs.events.VFileEvent
import com.intellij.openapi.wm.ToolWindowManager
import kotlinx.coroutines.*
import java.nio.file.Path
import kotlin.io.path.extension

class Startup : ProjectActivity {
    override suspend fun execute(project: Project) {
        withContext(Dispatchers.EDT) { project.service<ProofService>().start() }
    }
}

private val sources = setOf("cs", "fs", "fsi")
private val inputs = sources + setOf("csproj", "fsproj", "props", "targets")
private val ignored = setOf("bin", "obj", ".git", ".idea", ".worktrees", "node_modules", "artifacts")
private val markers = Regex("""\b(?:Contract\s*\.|Prove|ProveFails|Reachable|ConcurrentProve|ConcurrentAsync|DecisionTable|StateMachine|Trusted|AssumeContract|CheckOwnership|Borrowed\w*|Owned\w*|NoAlloc|NoEscape|NoOverflow|NoThrow|MustThrow|Throws|EquivalentTo|Deterministic|Pure|CONTRACTS_FULL)(?:Attribute)?\b""")
private const val initial = "Open a C# or F# file and choose Check Project."

@Service(Service.Level.PROJECT)
class ProofService(private val project: Project, private val scope: CoroutineScope) : Disposable {
    val settings get() = PropertiesComponent.getInstance(project)
    private val automatic get() = settings.getBoolean("dotnetprove.auto", true)
    private val live get() = settings.getBoolean("dotnetprove.live", true)
    private val root = project.basePath?.let { Path.of(it).normalize() }
    private val annotations = Annotations()
    private var active: Job? = null
    private var output = initial
    private var status = "DotNetProve"
    private var panel: ProofPanel? = null
    private var lastProject: Path? = null
    private var details = ""

    fun attach(view: ProofPanel) {
        panel = view
        view.render(status, details + output)
    }

    private fun render(title: String, text: String = "") {
        status = title
        output = text
        details = ""
        panel?.render(title, text)
    }

    private fun show(detail: String = "") {
        details = if (detail.isEmpty()) "" else "$detail\n\n"
        panel?.render(status, details + output)
        ToolWindowManager.getInstance(project).getToolWindow("DotNetProve")?.show()
    }

    private fun local(file: VirtualFile?): Path? {
        if (file == null || !file.isInLocalFileSystem || root == null) return null
        val path = file.toNioPath().normalize()
        if (!path.startsWith(root) || root.relativize(path).any { it.toString() in ignored }) return null
        return path.takeIf { it.extension.lowercase() in inputs || file.name in setOf("dotnet-prove.json", "global.json") }
    }

    fun start() {
        val events = EditorFactory.getInstance().eventMulticaster
        val docs = FileDocumentManager.getInstance()
        events.addEditorMouseListener(object : EditorMouseListener {
            override fun mouseClicked(event: EditorMouseEvent) {
                if (event.editor.project != project) return
                val badge = event.inlay?.renderer as? Badge ?: return
                show(badge.details)
                event.consume()
            }
        }, this)
        events.addDocumentListener(object : DocumentListener {
            override fun documentChanged(event: DocumentEvent) {
                if (local(docs.getFile(event.document)) != null) request(delayMs = 1500)
            }
        }, this)
        project.messageBus.connect(this).subscribe(FileEditorManagerListener.FILE_EDITOR_MANAGER,
            object : FileEditorManagerListener {
                override fun selectionChanged(event: FileEditorManagerEvent) {
                    if (local(event.newFile) != null) request()
                }
            })
        val connection = ApplicationManager.getApplication().messageBus.connect(this)
        connection.subscribe(FileDocumentManagerListener.TOPIC, object : FileDocumentManagerListener {
            override fun afterDocumentSaved(document: Document) {
                if (local(docs.getFile(document)) != null) request()
            }
        })
        connection.subscribe(VirtualFileManager.VFS_CHANGES, object : BulkFileListener {
            override fun after(events: List<VFileEvent>) {
                if (events.any { !it.isFromSave && local(it.file) != null }) request()
            }
        })
        request()
    }

    fun stop() {
        active?.cancel()
        annotations.clear()
        render("Stopped", "Check cancelled. No current proof results.")
    }

    // State and decorations belong to the EDT. Cancelling a job interrupts its
    // process wait and also prevents any obsolete result from reaching the editor.
    fun request(manual: Boolean = false, delayMs: Long = 900) {
        scope.launch(Dispatchers.EDT) {
            active?.cancel()
            annotations.clear()
            if (!manual && !automatic) {
                render("Automatic checks off", initial)
                return@launch
            }
            active = scope.launch(Dispatchers.EDT) {
                if (manual) show()
                render("Waiting for changes…")
                if (!manual) delay(delayMs)
                try {
                    checkActive(manual)
                } catch (cancel: CancellationException) {
                    throw cancel
                } catch (e: Exception) {
                    ensureActive()
                    annotations.clear()
                    render("Check incomplete", e.message ?: e.toString())
                }
            }
        }
    }

    private suspend fun checkActive(manual: Boolean) {
        if (!TrustedProjects.isProjectTrusted(project)) return render("Trust this project in Rider to allow proof builds.")
        val docs = FileDocumentManager.getInstance()
        val editor = FileEditorManager.getInstance(project).selectedTextEditor
        val selected = editor?.let { local(docs.getFile(it.document)) }
        if (root == null || selected == null) return render("No project selected", initial)
        val dirty = docs.unsavedDocuments.mapNotNull { doc ->
            local(docs.getFile(doc))?.let { it to doc }
        }
        if (dirty.any { it.first.extension.lowercase() !in sources } || (!live && dirty.isNotEmpty()))
            return render("Save changes to check this project.")
        val snapshots = dirty.associate { (path, doc) -> path to doc.immutableCharSequence }
        val text = editor.document.immutableCharSequence
        val version = editor.document.modificationStamp
        val previous = lastProject
        val target = withContext(Dispatchers.IO) {
            val path = projectFor(selected, root) ?: return@withContext null
            require(path.toRealPath().startsWith(root.toRealPath())) { "Project lies outside the Rider workspace." }
            if (!manual && path != previous && !markers.containsMatchIn(text)) return@withContext null
            path
        } ?: return render("No automatic check", initial)
        lastProject = target
        val preview = if (dirty.isEmpty()) "" else " · unsaved preview"
        val title = "${target.fileName}$preview"
        render("Checking $title…")
        val timeout = settings.getInt("dotnetprove.timeout", 5).coerceIn(1, 300)
        val coverage = settings.getBoolean("dotnetprove.coverage", false)
        val report = runInterruptible(Dispatchers.IO) {
            // The plugin JAR lives in <installation>/lib alongside the tool directory.
            val bundle = checkNotNull(PathManager.getJarForClass(ProofService::class.java)).parent.parent
            Runner(bundle).check(target, snapshots.mapValues { it.value.toString() }, timeout, coverage)
        }
        if (project.isDisposed || !TrustedProjects.isProjectTrusted(project)) return
        val paths = EditorFactory.getInstance().editorList.filter { it.project == project && !it.isDisposed }
            .mapNotNull { open -> local(docs.getFile(open.document))?.let { open to it } }
        val files = withContext(Dispatchers.IO) {
            paths.mapNotNull { (open, path) -> runCatching { open to path.toRealPath() }.getOrNull() }
        }
        if (editor.isDisposed || editor.document.modificationStamp != version || project.isDisposed)
            return render("Source changed. Check again.")
        for ((open, path) in files) {
            if (!open.isDisposed) annotations.show(open, path, report)
        }
        render("${report.summary}   ·   $title", report.output.toString())
    }

    override fun dispose() {
        active?.cancel()
        annotations.clear()
        panel = null
    }
}
