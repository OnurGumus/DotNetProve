using System.Text.RegularExpressions;
using System.Xml;
using System.Xml.Linq;

namespace ProofExport;

static class Projects
{
    static readonly Regex Full = new(@"(?<![\w.])CONTRACTS_FULL(?![\w.])");

    // Match a literal Include against the paths actually removed from this
    // snapshot. MSBuild expressions and unrelated files named Prove.* stay.
    static bool Removed(string project, string? include, HashSet<string> removed)
    {
        if (string.IsNullOrEmpty(include) || include.Contains('$') || include.StartsWith('/')) return false;
        var parts = project.Split('/').SkipLast(1).ToList();
        foreach (string part in include.Replace('\\', '/').Split('/'))
        {
            if (part == "..")
            {
                if (parts.Count == 0) return false;
                parts.RemoveAt(parts.Count - 1);
            }
            else if (part is not ("" or ".")) parts.Add(part);
        }
        return removed.Contains(string.Join('/', parts));
    }

    public static string Clean(string path, string text, string? original, HashSet<string> removed)
    {
        if (!text.Contains("DefineConstants") && removed.Count == 0) return text;
        var doc = XDocument.Parse(text, LoadOptions.SetLineInfo | LoadOptions.PreserveWhitespace);
        var baseline = original == null ? new XDocument() : XDocument.Parse(original);
        var deletes = new HashSet<XElement>();
        var changes = new List<(int Start, int End, string? Value)>();
        var starts = new List<int> { 0 };
        for (int i = 0; i < text.Length; i++) if (text[i] == '\n') starts.Add(i + 1);
        int Start(IXmlLineInfo item) => starts[item.LineNumber - 1] + item.LinePosition - 2;
        int End(XElement item)
        {
            int start = Start(item);
            if (!item.IsEmpty)
            {
                int close = text.IndexOf("</" + item.Name.LocalName + ">", start, StringComparison.Ordinal);
                if (close >= 0) return close + item.Name.LocalName.Length + 3;
            }
            else
            {
                int close = text.IndexOf("/>", start, StringComparison.Ordinal);
                if (close >= 0) return close + 2;
            }
            throw new InvalidDataException("cannot isolate the project element");
        }

        // A Debug-specific definition must not protect a new Release one.
        static bool Constants(XElement e) => e.Name.LocalName == "DefineConstants";
        var existing = baseline.Descendants().Where(Constants).ToList();
        var protectedDefinitions = existing.Where(e => Full.IsMatch(e.Value)).ToList();
        foreach (var item in doc.Descendants())
        {
            if (item.Name.LocalName == "Compile" && Removed(path, (string?)item.Attribute("Include"), removed))
                deletes.Add(item);
            if (!Constants(item) || !Full.IsMatch(item.Value)) continue;
            var originalDefinition = protectedDefinitions.Find(e => e.Value == item.Value
                && (string?)e.Attribute("Condition") == (string?)item.Attribute("Condition")
                && (string?)e.Parent?.Attribute("Condition") == (string?)item.Parent?.Attribute("Condition"));
            if (originalDefinition != null)
            {
                protectedDefinitions.Remove(originalDefinition);
                continue;
            }
            if (item.Nodes().Any(n => n is not XText || n is XCData))
                throw new InvalidDataException("complex DefineConstants value");
            int from = Start(item.FirstNode ?? throw new InvalidDataException("empty DefineConstants value")) + 1;
            int to = text.IndexOf('<', from);
            string constants = text[from..to];
            // Detection uses decoded XML. Never splice raw offsets into
            // an entity or mistake a numeric character reference for a separator.
            if (constants.Contains('&'))
                throw new InvalidDataException("entity-encoded DefineConstants requires manual review");
            var tokens = constants.Split(';', ',').Where(s => s.Trim() != "CONTRACTS_FULL").ToList();
            if (tokens.Count == 0 || tokens.All(s => s.Trim() is "" or "$(DefineConstants)") &&
                !existing.Any(e => e.Value.Trim() == "$(DefineConstants)"))
                deletes.Add(item);
            else
            {
                string value = Regex.Replace(constants, @"(^|[;,])\s*CONTRACTS_FULL\s*(?=[;,]|$)", "")
                    .TrimStart(';', ',');
                if (Full.IsMatch(value)) throw new InvalidDataException("ambiguous CONTRACTS_FULL definition");
                changes.Add((from, to, value));
            }
        }
        if (protectedDefinitions.Count != 0 &&
            (changes.Count != 0 || deletes.Any(Constants)))
            throw new InvalidDataException("cannot distinguish an edited CONTRACTS_FULL definition from a new one");
        foreach (var group in deletes.Select(e => e.Parent).Distinct().ToArray())
        {
            if (group?.Name.LocalName is not ("ItemGroup" or "PropertyGroup")) continue;
            if (group.Nodes().All(n => n is XElement e ? deletes.Contains(e) : n is XText t && string.IsNullOrWhiteSpace(t.Value))
                && !baseline.Descendants(group.Name).Any(g => !g.HasElements))
            {
                deletes.ExceptWith(group.Elements());
                deletes.Add(group);
            }
        }
        changes.AddRange(deletes.Select(e => (Start(e), End(e), (string?)null)));
        foreach (var (start, end, value) in changes.OrderByDescending(e => e.Start))
            text = value == null ? SourceEdits.Remove(text, start, end, semicolon: false) : text[..start] + value + text[end..];
        if (changes.Count != 0) XDocument.Parse(text);
        return text;
    }
}
