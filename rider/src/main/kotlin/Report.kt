package novian.dotnetprove

import com.google.gson.JsonObject
import com.google.gson.JsonParser
import java.nio.file.Path

enum class Verdict(val label: String) {
    FAILED("Failed"), ERROR("Check error"), SKIPPED("Skipped"), UNKNOWN("Undecided"),
    CONDITIONAL("Conditional"), BOUNDED("Bounded"), EXPECTED("Expected outcome"), PROVED("Proven")
}

internal fun verdict(ok: Boolean, proved: Boolean, result: String): Verdict {
    if (ok) return when {
        result.startsWith("proved for spans up to ") -> Verdict.BOUNDED
        !result.startsWith("proved") -> Verdict.EXPECTED
        !proved || " (assuming " in result || " (conditional on " in result -> Verdict.CONDITIONAL
        else -> Verdict.PROVED
    }
    return when {
        result.startsWith("skipped:") -> Verdict.SKIPPED
        result.startsWith("z3 failed:") -> Verdict.ERROR
        result.startsWith("relies on ") || "could not decide" in result ||
            "z3 says unknown" in result || "timed out" in result -> Verdict.UNKNOWN
        else -> Verdict.FAILED
    }
}

data class Location(val file: Path, val line: Int)
data class Check(val at: Location?, val name: String, val verdict: Verdict, val detail: String)
data class Issue(val at: Location?, val column: Int, val warning: Boolean, val detail: String, val input: String?)
enum class Coverage { FAILED, PARTIAL, MISSING, FULL }

class Report {
    val checks = mutableListOf<Check>()
    val issues = mutableListOf<Issue>()
    val coverage = mutableMapOf<Location, Coverage>()
    val output = StringBuilder()
    val summary get() = checks.groupingBy { it.verdict }.eachCount().toSortedMap()
        .map { (kind, count) -> "$count ${kind.label.lowercase()}" }
        .joinToString("   ·   ").ifEmpty { "No proof results" }

    private data class Point(val at: Location, val required: Set<Int>, val hits: MutableSet<Int> = mutableSetOf(),
                             var conditional: Boolean = false)
    private val diagnostic = Regex("""(.+?): (error|warning) (PROVE\d+): (.+)""")
    private val position = Regex("""(.+)\((\d+),(\d+)\)""")

    // Point identifiers start over at zero for each assembly. Require all widths
    // for every point on the line in every target before marking it green.
    fun parse(text: String, target: String, resolve: (String) -> Path) {
        val points = mutableMapOf<Int, Point>()
        var current: Verdict? = null
        fun location(row: JsonObject): Location? {
            val file = row["file"]?.takeUnless { it.isJsonNull }?.asString ?: return null
            val line = row["line"]?.takeUnless { it.isJsonNull }?.asInt ?: return null
            return if (line > 0) Location(resolve(file), line - 1) else null
        }
        for (line in text.lineSequence()) {
            if (line.startsWith("PROVE_COVERAGE ")) {
                val map = JsonParser.parseString(line.substringAfter(' ')).asJsonObject
                val widths = map["widths"].asJsonArray.map { it.asInt }.toSet()
                val declarations = map["declarations"].asJsonArray.map { it.asInt }.toSet()
                map["points"].asJsonArray.forEachIndexed { index, p ->
                    val at = location(p.asJsonObject)
                    if (at != null && index !in declarations) points[index] = Point(at, widths)
                }
            } else if (line.startsWith("PROVE_EDITOR ")) {
                val row = JsonParser.parseString(line.substringAfter(' ')).asJsonObject
                val result = row["result"].asString
                val width = row["width"].asInt
                val kind = verdict(row["ok"].asBoolean, row["proved"].asBoolean, result)
                current = kind
                checks += Check(location(row), row["name"].asString, kind, "$target · $width-bit · $result")
                fun hit(id: Int) {
                    val point = points[id] ?: return
                    if (kind == Verdict.PROVED && row["coverageConditional"]?.asBoolean == false)
                        point.hits += width
                    else if (kind in listOf(Verdict.CONDITIONAL, Verdict.BOUNDED, Verdict.PROVED))
                        point.conditional = true
                }
                row["reached"]?.takeIf { it.isJsonArray }?.asJsonArray?.forEach { hit(it.asInt) }
                row["dataflow"]?.takeIf { it.isJsonObject }?.asJsonObject?.get("points")?.asJsonArray?.forEach { hit(it.asInt) }
            } else if (line == "PROVE_FAILURE") {
                issues.lastOrNull()?.at?.let { coverage[it] = Coverage.FAILED }
            } else if (!line.startsWith("PROVE_")) {
                if (line.isNotBlank()) output.appendLine(line)
                val (place, severity, code, message) = diagnostic.matchEntire(line)?.destructured ?: continue
                val pos = position.matchEntire(place)?.groupValues
                val at = pos?.let { Location(resolve(it[1]), it[2].toInt() - 1) }
                val warning = severity == "warning" || code == "PROVE003" ||
                    current == Verdict.SKIPPED || current == Verdict.UNKNOWN
                val input = if (!warning && current == Verdict.FAILED && code == "PROVE001" && " at " in message)
                    message.substringAfter(" when ", "").ifBlank { null } else null
                issues += Issue(at, pos?.get(3)?.toInt()?.minus(1) ?: 0, warning, "$target · $code · $message", input)
            }
        }
        for (point in points.values) {
            val state = when {
                point.required.isNotEmpty() && point.hits.containsAll(point.required) -> Coverage.FULL
                point.conditional || point.hits.isNotEmpty() -> Coverage.PARTIAL
                else -> Coverage.MISSING
            }
            coverage.merge(point.at, state) { a, b ->
                if (a == b || a == Coverage.FAILED) a else Coverage.PARTIAL
            }
        }
    }
}
