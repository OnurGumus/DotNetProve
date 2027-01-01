package novian.dotnetprove

import com.intellij.openapi.actionSystem.AnActionEvent
import com.intellij.openapi.components.service
import com.intellij.openapi.project.DumbAware
import com.intellij.openapi.project.DumbAwareAction
import com.intellij.openapi.project.Project
import com.intellij.openapi.wm.ToolWindow
import com.intellij.openapi.wm.ToolWindowFactory
import com.intellij.ui.components.JBCheckBox
import com.intellij.ui.components.JBLabel
import com.intellij.ui.components.JBScrollPane
import com.intellij.ui.components.JBTextArea
import com.intellij.ui.content.ContentFactory
import com.intellij.util.ui.JBUI
import java.awt.BorderLayout
import java.awt.FlowLayout
import javax.swing.*

class CheckAction : DumbAwareAction() {
    override fun actionPerformed(e: AnActionEvent) {
        e.project?.service<ProofService>()?.request(manual = true)
    }
}

class ProofWindow : ToolWindowFactory, DumbAware {
    override fun createToolWindowContent(project: Project, toolWindow: ToolWindow) {
        val service = project.service<ProofService>()
        val panel = ProofPanel(service)
        service.attach(panel)
        toolWindow.contentManager.addContent(ContentFactory.getInstance().createContent(panel, "", false))
    }
}

class ProofPanel(private val service: ProofService) : JPanel(BorderLayout()) {
    private val summary = JBLabel().apply { border = JBUI.Borders.empty(4, 10, 6, 10) }
    private val log = JBTextArea().apply {
        isEditable = false
        lineWrap = true
        wrapStyleWord = true
        border = JBUI.Borders.empty(6, 10)
    }

    init {
        val controls = JPanel(FlowLayout(FlowLayout.LEADING))
        controls.add(JButton("Check Project").apply { addActionListener { service.request(manual = true) } })
        controls.add(JButton("Stop").apply { addActionListener { service.stop() } })
        fun toggle(name: String, key: String, default: Boolean) {
            controls.add(JBCheckBox(name, service.settings.getBoolean(key, default)).apply {
                addActionListener {
                    service.settings.setValue(key, isSelected, default)
                    service.request()
                }
            })
        }
        toggle("Automatic", "dotnetprove.auto", true)
        toggle("Unsaved edits", "dotnetprove.live", true)
        toggle("Coverage", "dotnetprove.coverage", false)
        controls.add(JBLabel("Solver timeout (s)"))
        val seconds = service.settings.getInt("dotnetprove.timeout", 5).coerceIn(1, 300)
        controls.add(JSpinner(SpinnerNumberModel(seconds, 1, 300, 1)).apply {
            addChangeListener {
                service.settings.setValue("dotnetprove.timeout", value as Int, 5)
                service.request()
            }
        })
        add(JPanel(BorderLayout()).apply {
            add(JBScrollPane(controls, ScrollPaneConstants.VERTICAL_SCROLLBAR_NEVER,
                ScrollPaneConstants.HORIZONTAL_SCROLLBAR_AS_NEEDED).apply { border = null }, BorderLayout.NORTH)
            add(summary, BorderLayout.SOUTH)
        }, BorderLayout.NORTH)
        add(JBScrollPane(log), BorderLayout.CENTER)
    }

    fun render(title: String, details: String) {
        summary.text = title
        log.text = details
        log.caretPosition = 0
    }
}
