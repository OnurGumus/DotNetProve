package novian.dotnetprove

import com.google.gson.Gson
import com.intellij.execution.configurations.PathEnvironmentVariableUtil
import java.nio.file.Files
import java.nio.file.Path
import java.util.concurrent.TimeUnit
import kotlin.io.path.extension
import kotlin.io.path.deleteRecursively
import kotlin.io.path.ExperimentalPathApi
import kotlin.io.path.isRegularFile
import kotlin.io.path.readLines
import kotlin.io.path.readText
import kotlin.io.path.writeText

private val sourceTypes = mapOf("cs" to "csproj", "fs" to "fsproj")

fun projectFor(file: Path, root: Path): Path? {
    if (!file.startsWith(root)) return null
    if (file.extension.lowercase() in sourceTypes.values) return file
    val type = sourceTypes[file.extension.lowercase()] ?: return null
    var dir = file.parent
    while (dir != null && dir.startsWith(root)) {
        val candidates = Files.newDirectoryStream(dir).use { entries ->
            entries.filter { it.extension.equals(type, true) && it.isRegularFile() }
        }
        if (candidates.size > 1) error("Multiple projects here. Open the intended .$type file and run Check Project.")
        if (candidates.isNotEmpty()) return candidates.single()
        dir = dir.parent
    }
    return null
}

private fun policy(directory: Path): String {
    var dir: Path? = directory
    while (dir != null) {
        val policy = dir.resolve("dotnet-prove.json")
        if (policy.isRegularFile()) return policy.toString()
        if (Files.exists(dir.resolve(".git"))) break
        dir = dir.parent
    }
    return "none"
}

internal fun solverPath(os: String, arch: String): String {
    val platform = when {
        os.startsWith("Mac", ignoreCase = true) -> "osx"
        os.startsWith("Windows", ignoreCase = true) -> "win"
        os.equals("Linux", ignoreCase = true) -> "linux"
        else -> error("Unsupported system: $os")
    }
    val cpu = when (arch.lowercase()) {
        "amd64", "x86_64", "x64" -> "x64"
        "arm64", "aarch64" -> "arm64"
        else -> error("Unsupported architecture: $arch")
    }
    val executable = if (platform == "win") "z3.exe" else "z3"
    return "tool/z3/$platform-$cpu/$executable"
}

class Runner(private val bundle: Path) {
    private fun bundledSolver(): Path {
        val solver = bundle.resolve(solverPath(System.getProperty("os.name"), System.getProperty("os.arch")))
        check(solver.isRegularFile()) { "Missing bundled solver at $solver" }
        if (!Files.isExecutable(solver)) {
            check(solver.toFile().setExecutable(true, true)) { "Cannot make $solver executable" }
        }
        return solver
    }

    // Finder-launched IDEs can have a different PATH from the login shell.
    private val dotnet = PathEnvironmentVariableUtil.findFirst("dotnet")?.toString()
        ?: listOf("/usr/local/share/dotnet/dotnet", "/opt/homebrew/bin/dotnet")
            .firstOrNull { Files.isExecutable(Path.of(it)) } ?: "dotnet"

    @OptIn(ExperimentalPathApi::class)
    fun check(project: Path, snapshots: Map<Path, String>, timeout: Int, coverage: Boolean): Report {
        val work = Files.createTempDirectory("dotnetprove-rider-").toRealPath()
        try {
            return run(project.toRealPath(), snapshots, timeout, coverage, work)
        } finally {
            work.deleteRecursively()
        }
    }

    private fun run(project: Path, snapshots: Map<Path, String>, timeout: Int, coverage: Boolean, work: Path): Report {
        val deadline = System.nanoTime() + TimeUnit.SECONDS.toNanos(120)
        val cwd = project.parent
        fun execute(args: List<String>, editor: Boolean = false): Pair<Int, String> {
            if (Thread.interrupted()) throw InterruptedException()
            val log = work.resolve("process.log")
            val builder = ProcessBuilder(listOf(dotnet) + args).directory(cwd.toFile())
                .redirectErrorStream(true).redirectOutput(log.toFile())
            builder.environment().apply {
                keys.removeIf { it.uppercase() in setOf("PROVE_ONLY", "PROVE_WIDTHS", "PROVE_KEEP", "PROVE_REPORT",
                    "DOTNETPROVE_CACHE_FILE", "DOTNETPROVE_CACHE_CONTEXT") }
                put("DOTNET_PROCESSOR_COUNT", "2")
                put("DOTNET_NOLOGO", "1")
                if (editor) {
                    put("DOTNETPROVE_EDITOR", "1")
                    put("DOTNETPROVE_LINE_COVERAGE", if (coverage) "1" else "")
                    val customSolver = !get("Z3").isNullOrBlank()
                    if (!customSolver) put("Z3", bundledSolver().toString())
                    put("DOTNETPROVE_SMALL_INPUTS", if (customSolver) "0" else "1")
                }
            }
            val process = builder.start()
            try {
                process.outputStream.close()
                check(process.waitFor(deadline - System.nanoTime(), TimeUnit.NANOSECONDS)) {
                    "Check exceeded 120 seconds. Results unresolved."
                }
                return process.exitValue() to log.readText()
            } finally {
                if (process.isAlive) {
                    process.descendants().use { children -> children.toList().asReversed().forEach { it.destroyForcibly() } }
                    process.destroyForcibly()
                    process.waitFor(5, TimeUnit.SECONDS)
                }
            }
        }

        val manifest = work.resolve("outputs.txt")
        val args = mutableListOf("build", project.toString(), "--nologo", "--verbosity", "quiet", "--tl:off",
            "-m:1", "-nr:false", "-c", "Release", "-p:ArtifactsPath=$work", "-p:NuGetInteractive=false",
            "-p:BuildInParallel=false", "-p:RunAnalyzers=false", "-p:DebugType=portable", "-p:DebugSymbols=true",
            "-p:GeneratePackageOnBuild=false", "-p:ZeroBuildsNative=false", "-p:UseSharedCompilation=false",
            "-p:BeforeMicrosoftNETSdkTargets=${bundle.resolve("DotNetProve.props")}",
            "-p:CustomAfterMicrosoftCommonTargets=${bundle.resolve("DotNetProve.targets")}",
            "-p:DotNetProveManifest=$manifest")
        val copies = mutableMapOf<String, String>()
        val originals = mutableMapOf<Path, Path>()
        for ((path, text) in snapshots) {
            val original = path.toRealPath()
            val copy = Files.createTempDirectory(work, "src").resolve(path.fileName)
            copy.writeText(text)
            copies[original.toString()] = copy.toString()
            copies[path.toString()] = copy.toString()
            originals[copy] = original
        }
        if (copies.isNotEmpty()) {
            val overlay = work.resolve("sources.json")
            overlay.writeText(Gson().toJson(copies))
            args += "-p:DotNetProvePreview=$overlay"
        }
        val (buildCode, output) = execute(args)
        check(buildCode == 0 && manifest.isRegularFile()) { "Proof build failed.\n$output" }
        val lines = manifest.readLines().map { it.removePrefix("\uFEFF") }
        check(lines.none { it.startsWith("|zero") }) { "Zero targets are not supported in Rider yet." }
        check(lines.none { it in copies }) { "A preview source was ignored. Save and check again." }
        val targets = lines.map { it.split('|') }.filter { it.size == 4 && Path.of(it[0]) == project }
        check(targets.isNotEmpty() && targets.distinctBy { it[1] }.size == targets.size) {
            "MSBuild did not report a distinct assembly for each target."
        }
        val report = Report()
        report.output.appendLine(output.trim())
        for ((_, assembly, framework, platform) in targets) {
            val prove = mutableListOf(bundle.resolve("tool/DotNetProve.dll").toString(), assembly,
                "--trust-file", policy(cwd), "--report", "msbuild", "--timeout", timeout.toString())
            when (platform.lowercase()) {
                "x86", "arm", "arm32" -> prove += listOf("--widths", "32")
                "x64", "arm64", "ia64" -> prove += listOf("--widths", "64")
            }
            val (code, text) = execute(prove, true)
            val before = report.issues.size
            val count = report.checks.size
            report.output.appendLine("[$framework] $assembly")
            report.parse(text, framework) { path ->
                val file = cwd.resolve(path).normalize()
                originals[file] ?: file
            }
            check(code == 0 || (code == 1 && report.issues.size > before)) {
                "Prover exited with code $code.\n${report.output}"
            }
            if (report.checks.size == count || report.issues.drop(before).any { "PROVE003" in it.detail })
                error("No proof checks found for $framework.\n${report.output}")
        }
        return report
    }
}
