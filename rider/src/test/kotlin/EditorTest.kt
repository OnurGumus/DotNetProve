package novian.dotnetprove

import com.intellij.openapi.actionSystem.ActionManager
import com.intellij.openapi.editor.EditorFactory
import com.intellij.testFramework.ApplicationRule
import com.intellij.openapi.application.ApplicationManager
import org.junit.Rule
import kotlin.test.*
import java.nio.file.Path

class EditorTest {
    @get:Rule val app = ApplicationRule()

    @Test
    fun testInlineCounterexample() = ApplicationManager.getApplication().invokeAndWait {
        assertNotNull(ActionManager.getInstance().getAction("DotNetProve.Check"))
        val factory = EditorFactory.getInstance()
        val document = factory.createDocument("let next n =\n    n + 1")
        val editor = factory.createEditor(document)
        val file = Path.of("Counter.fs")
        val at = Location(file, 1)
        val marks = Annotations()
        try {
            val report = Report()
            report.checks += Check(at, "next", Verdict.FAILED, "test")
            report.issues += Issue(at, 4, false, "breaks Ensures", "n = 2147483647")
            report.coverage[at] = Coverage.FAILED
            marks.show(editor, file, report)
            val inlays = editor.inlayModel
            val inline = inlays.getAfterLineEndElementsInRange(0, document.textLength).single()
            assertEquals("Fails when n = 2147483647", (inline.renderer as Badge).label)
            assertEquals(0, inlays.getBlockElementsInRange(0, document.textLength).single().offset)
            assertTrue(editor.markupModel.allHighlighters.any { it.errorStripeTooltip != null })
            marks.clear()
            assertFalse(inline.isValid)
            assertFalse(inlays.hasBlockElements())
            assertEquals("let next n =\n    n + 1", document.text)
        } finally {
            marks.clear()
            factory.releaseEditor(editor)
        }
    }
}
