package novian.dotnetprove

import com.intellij.openapi.editor.*
import com.intellij.openapi.editor.colors.CodeInsightColors
import com.intellij.openapi.editor.colors.EditorFontType
import com.intellij.openapi.editor.markup.*
import com.intellij.openapi.util.Disposer
import com.intellij.openapi.util.text.StringUtil
import com.intellij.ui.JBColor
import com.intellij.util.ui.JBUI
import java.awt.Color
import java.awt.Graphics2D
import java.awt.geom.Rectangle2D
import java.nio.file.Path

private val green = JBColor(0x15744B, 0x63C49B)
private val red = JBColor(0xBA303A, 0xFF8484)
private val amber = JBColor(0x986000, 0xEBB263)

class Badge(val label: String, val details: String, private val color: Color, private val indent: Int) :
    EditorCustomElementRenderer {
    private fun font(editor: Editor) = editor.colorsScheme.getFont(EditorFontType.PLAIN).let {
        it.deriveFont(it.size2D * 0.88f)
    }
    override fun calcWidthInPixels(inlay: Inlay<*>): Int =
        indent + inlay.editor.contentComponent.getFontMetrics(font(inlay.editor)).stringWidth(label) + JBUI.scale(8)

    override fun paint(inlay: Inlay<*>, g: Graphics2D, targetRegion: Rectangle2D, textAttributes: TextAttributes) {
        val copy = g.create() as Graphics2D
        try {
            copy.font = font(inlay.editor)
            copy.color = color
            val baseline = targetRegion.centerY + (copy.fontMetrics.ascent - copy.fontMetrics.descent) / 2
            copy.drawString(label, targetRegion.x.toInt() + indent, baseline.toInt())
        } finally {
            copy.dispose()
        }
    }
}

class Annotations {
    private val markers = mutableListOf<RangeHighlighter>()
    private val badges = mutableListOf<Inlay<*>>()

    fun clear() {
        markers.filter { it.isValid }.forEach { it.dispose() }
        badges.filter { it.isValid }.forEach { Disposer.dispose(it) }
        markers.clear()
        badges.clear()
    }

    fun show(editor: Editor, file: Path, report: Report) {
        val doc = editor.document
        val model = editor.markupModel
        val lines = 0 until doc.lineCount
        fun text(n: Int) = doc.charsSequence.subSequence(doc.getLineStartOffset(n), doc.getLineEndOffset(n)).toString()

        for ((line, issues) in report.issues.filter { it.at?.file == file }.groupBy { it.at!!.line }) {
            if (line !in lines) continue
            val end = doc.getLineEndOffset(line)
            val start = doc.getLineStartOffset(line)
            if (end == start) continue
            val warning = issues.all { it.warning }
            val color = if (warning) CodeInsightColors.WARNINGS_ATTRIBUTES else CodeInsightColors.ERRORS_ATTRIBUTES
            val offset = (start + issues.minOf { it.column }).coerceIn(start, end - 1)
            val mark = model.addRangeHighlighter(color, offset, end,
                if (warning) HighlighterLayer.WARNING else HighlighterLayer.ERROR, HighlighterTargetArea.EXACT_RANGE)
            val details = issues.joinToString("\n") { it.detail }
            mark.errorStripeTooltip = "<html>" + StringUtil.escapeXmlEntities(details).replace("\n", "<br>") + "</html>"
            markers += mark
            val inputs = issues.mapNotNull { it.input }.distinct()
            if (inputs.isEmpty()) continue
            val brief = inputs.first().replace(Regex(""" \(0x[\da-fA-F]+\)(?=, |$)"""), "")
            val label = "Fails when " + brief.take(80) + (if (brief.length > 80) "…" else "") +
                if (inputs.size > 1) " (+${inputs.size - 1})" else ""
            editor.inlayModel.addAfterLineEndElement(end, true, Badge(label, details, red, JBUI.scale(12)))?.let(badges::add)
        }

        // Portable PDBs commonly point to the first statement in the body.
        // Only move up to a declaration when the compiled name is visible.
        fun anchor(check: Check): Int {
            val first = check.at!!.line
            val name = Regex("""\b${Regex.escape(check.name)}\b""")
            for (n in first downTo maxOf(0, first - 8)) {
                val row = text(n).trimStart()
                if (name.containsMatchIn(row) && !row.startsWith("//") &&
                    (row.startsWith("let ") || row.startsWith("member ") || row.substringBefore(check.name).contains(' ')))
                    return n
                if (row == "}") break
            }
            return first
        }
        val checks = report.checks.filter { it.at?.file == file && it.at.line in lines }
        for ((line, group) in checks.groupBy(::anchor)) {
            val kind = group.minOf { it.verdict }
            val color = when (kind) {
                Verdict.PROVED -> green
                Verdict.FAILED, Verdict.ERROR -> red
                else -> amber
            }
            val label = "∀  ${kind.label}  ·  " + group.map { it.name }.distinct().joinToString().take(80)
            val details = group.joinToString("\n") { "${it.name} · ${it.verdict.label} · ${it.detail}" }
            val start = doc.getLineStartOffset(line)
            val offset = start + text(line).takeWhile { it.isWhitespace() }.length
            val indent = editor.offsetToXY(offset).x.coerceAtLeast(0)
            editor.inlayModel.addBlockElement(start, true, true, 0, Badge(label, details, color, indent))?.let(badges::add)
        }

        for ((at, state) in report.coverage) {
            if (at.file != file || at.line !in lines) continue
            val mark = model.addLineHighlighter(at.line, HighlighterLayer.ADDITIONAL_SYNTAX, null)
            mark.lineMarkerRenderer = LineMarkerRenderer { _, graphics, rect ->
                graphics.color = when (state) {
                    Coverage.FULL -> green
                    Coverage.PARTIAL -> amber
                    Coverage.FAILED -> red
                    Coverage.MISSING -> JBColor.GRAY
                }
                graphics.fillRect(rect.x, rect.y, JBUI.scale(3), rect.height)
            }
            markers += mark
        }
    }
}
