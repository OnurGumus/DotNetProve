using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Security.Cryptography;

// Where an Assume in a compiled F# method came from. Unknown means that the
// matching source was not available to tell.
enum AssumeOrigin { Written, Inlined, Unknown }

// Source text with comments, strings and character literals blanked out.
// Every other character keeps its line and column.
static class FSharpText
{
    public static string[] Lines(string text)
    {
        var kept = text.ToCharArray();
        int i = 0;
        bool At(string s) => string.CompareOrdinal(text, i, s, 0, s.Length) == 0;
        void Blank(int count)
        {
            for (int end = Math.Min(text.Length, i + count); i < end; i++)
                if (kept[i] is not ('\r' or '\n')) kept[i] = ' ';
        }
        void Quoted(string close, bool escapes, bool doubled)
        {
            while (i < text.Length)
            {
                if (escapes && text[i] == '\\') Blank(2);
                else if (doubled && At("\"\"")) Blank(2);
                else if (At(close)) { Blank(close.Length); return; }
                else Blank(1);
            }
        }
        while (i < text.Length)
        {
            if (At("//"))
                while (i < text.Length && text[i] is not ('\r' or '\n')) Blank(1);
            else if (At("(*)")) i += 3; // the multiplication operator
            else if (At("(*"))
            {
                int depth = 0;
                do
                {
                    if (At("(*")) { depth++; Blank(2); }
                    else if (At("*)")) { depth--; Blank(2); }
                    else Blank(1);
                } while (depth > 0 && i < text.Length);
            }
            else if (At("\"\"\"")) { Blank(3); Quoted("\"\"\"", escapes: false, doubled: false); }
            else if (At("@\"") || At("$@\"") || At("@$\""))
            {
                Blank(text[i + 1] == '"' ? 2 : 3);
                Quoted("\"", escapes: false, doubled: true);
            }
            else if (At("\"")) { Blank(1); Quoted("\"", escapes: true, doubled: false); }
            // A quote can also end a name (x') or start a type variable ('a).
            else if (text[i] == '\'' && (i == 0 || !Name(text[i - 1])) && CharLength(text, i) is > 0 and var length) Blank(length);
            else i++;
        }
        return new string(kept).ReplaceLineEndings("\n").Split('\n');
    }

    static bool Name(char c) => char.IsLetterOrDigit(c) || c is '_' or '\'';

    static int CharLength(string text, int at)
    {
        if (at + 2 < text.Length && text[at + 1] != '\\' && text[at + 2] == '\'') return 3;
        if (at + 2 >= text.Length || text[at + 1] != '\\') return 0;
        int end = text.IndexOf('\'', at + 3 <= text.Length ? at + 3 : text.Length);
        return end > 0 && end - at <= 12 ? end - at + 1 : 0;
    }

    // Each use of the name Assume inside a source range. Certain ones write
    // out Prove or Contract. Another type can have an Assume of its own, and
    // a function body here compiles to a method of its own.
    public static IEnumerable<(int Line, int Column, bool Certain)> Assumes(string[] lines, SourceSpan span)
    {
        foreach (var (line, column) in Uses(lines, span, "Assume"))
            yield return (line, column, Qualifier(lines[line - 1], column - 1) is "Prove" or "Contract" or "System.Diagnostics.Contracts.Contract"
                && !new[] { "fun", "function", "lazy" }.Any(word => Uses(lines, span with { endLine = line, endColumn = column }, word).Any()));
    }

    // The dotted name written before a member.
    static string Qualifier(string text, int member)
    {
        if (member == 0 || text[member - 1] != '.') return "";
        int start = member - 1;
        while (start > 0 && (Name(text[start - 1]) || text[start - 1] == '.')) start--;
        return text[start..(member - 1)];
    }

    static IEnumerable<(int Line, int Column)> Uses(string[] lines, SourceSpan span, string word)
    {
        for (int line = span.line; line <= Math.Min(span.endLine, lines.Length); line++)
        {
            string text = lines[line - 1];
            int from = line == span.line ? span.column - 1 : 0;
            int to = line == span.endLine ? Math.Min(span.endColumn - 1, text.Length) : text.Length;
            for (int at = from; at <= to - word.Length && (at = text.IndexOf(word, at, to - at, StringComparison.Ordinal)) >= 0; at += word.Length)
                if ((at == 0 || !Name(text[at - 1])) && (at + word.Length == text.Length || !Name(text[at + word.Length])))
                    yield return (line, at + 1);
        }
    }
}

sealed partial class Module
{
    readonly Dictionary<DocumentHandle, string[]?> _sources = new();
    // F# methods with an Assume that another method could absorb. Workers
    // publish one complete list, so a repeated scan is harmless.
    public MethodDefinitionHandle[]? InlinableAssumes;

    // The compiler gives code copied from a helper the location of the call
    // it replaced. Such an Assume is not written at its own location.
    public Dictionary<int, AssumeOrigin> AssumeOrigins(MethodDefinitionHandle h, IReadOnlyList<int> calls)
    {
        var unknown = calls.ToDictionary(c => c, _ => AssumeOrigin.Unknown);
        if (SpanAt(h, 0) is null || _pdb is not { } pdb) return unknown;
        var points = pdb.GetMethodDebugInformation(h.ToDebugInformationHandle()).GetSequencePoints()
            .Where(p => !p.IsHidden).OrderBy(p => p.Offset).ToArray();
        var claims = new Dictionary<int, HashSet<(int, int, bool Certain)>>();
        foreach (int call in calls)
        {
            var before = points.Where(p => p.Offset <= call).ToArray();
            if (before.Length == 0 || Source(pdb, before[^1].Document) is not { } lines) return unknown;
            // The argument has its own range inside that of the statement.
            var at = Span(before[^1]);
            claims[call] = before.Reverse().Where(p => p.Document == before[^1].Document && Contains(Span(p), at))
                .Select(p => FSharpText.Assumes(lines, Span(p)).ToHashSet()).FirstOrDefault(found => found.Count != 0) ?? [];
        }
        // A copy inside the argument of a written Assume shares its range.
        // Nothing tells those calls apart, so treat all of them as copies.
        return calls.ToDictionary(c => c, c =>
        {
            var rivals = claims.Values.Where(other => other.Overlaps(claims[c])).ToArray();
            return claims[c].Count == 0 || rivals.Length > rivals.SelectMany(r => r).Distinct().Count()
                ? AssumeOrigin.Inlined : claims[c].All(use => use.Certain) ? AssumeOrigin.Written : AssumeOrigin.Unknown;
        });

        static SourceSpan Span(SequencePoint p) => new("", p.StartLine, p.StartColumn, p.EndLine, p.EndColumn);
        static bool Contains(SourceSpan outer, SourceSpan inner) =>
            (outer.line, outer.column).CompareTo((inner.line, inner.column)) <= 0 &&
            (outer.endLine, outer.endColumn).CompareTo((inner.endLine, inner.endColumn)) >= 0;
    }

    string[]? Source(MetadataReader pdb, DocumentHandle handle)
    {
        lock (_metadataLock)
        {
            if (!_sources.TryGetValue(handle, out var lines))
                _sources[handle] = lines = ReadSource(pdb.GetDocument(handle), pdb);
            return lines;
        }
    }

    // Accept only the exact file that was compiled. A deterministic build
    // records /_/src/A.fs, so look for its tail above the assembly as well.
    string[]? ReadSource(Document document, MetadataReader pdb)
    {
        var expected = pdb.GetBlobBytes(document.Hash);
        if (expected.Length is not (20 or 32)) return null;
        string name = pdb.GetString(document.Name);
        IEnumerable<string> Paths()
        {
            yield return name;
            var parts = name.Split('/', '\\');
            foreach (string start in new[] { Path.GetDirectoryName(Path.GetFullPath(_path))!, Environment.CurrentDirectory })
                for (string? folder = start; folder != null; folder = Path.GetDirectoryName(folder))
                    for (int skip = 1; skip < parts.Length; skip++)
                        yield return Path.Combine([folder, .. parts[skip..]]);
        }
        foreach (string path in Paths().Distinct())
            try
            {
                if (!File.Exists(path)) continue;
                var bytes = File.ReadAllBytes(path);
                if (!(expected.Length == 32 ? SHA256.HashData(bytes) : SHA1.HashData(bytes)).AsSpan().SequenceEqual(expected)) continue;
                using var reader = new StreamReader(new MemoryStream(bytes));
                return FSharpText.Lines(reader.ReadToEnd());
            }
            catch (Exception e) when (e is IOException or UnauthorizedAccessException) { }
        return null;
    }
}

sealed partial class Proof
{
    Dictionary<int, AssumeOrigin>? _assumeOrigins;

    static bool AssumeCall(Callee? callee) => callee is { } c &&
        (c.Key == "Prove::Assume(Boolean)Void" || Short(c.Key) == ContractType + "Assume");

    IEnumerable<int> AssumeCalls(MethodRef method)
    {
        int rva = method.M.R.GetMethodDefinition(method.H).RelativeVirtualAddress;
        return rva == 0 ? [] : Calls(method.M, method.M.Pe.GetMethodBody(rva).GetILReader())
            .Where(c => AssumeCall(c.Target)).Select(c => c.End - 5);
    }

    // Release F# can copy a helper, or even another spec, into this method.
    AssumeOrigin OriginOf(MethodRef method, int pc)
    {
        if (!method.M.IsFSharp) return AssumeOrigin.Written;
        _assumeOrigins ??= method.M.AssumeOrigins(method.H, AssumeCalls(method).ToArray());
        var origin = _assumeOrigins.GetValueOrDefault(pc, AssumeOrigin.Unknown);
        return origin == AssumeOrigin.Unknown && !CouldInlineAssume(method) ? AssumeOrigin.Written : origin;
    }

    // Without the source, only the absence of any candidate settles it.
    bool CouldInlineAssume(MethodRef method) => world.Modules.Where(m => m.R.IsAssembly && m.IsFSharp).Any(m =>
        (m.InlinableAssumes ??= m.R.MethodDefinitions.Where(h =>
            (m.R.GetMethodDefinition(h).ImplAttributes & System.Reflection.MethodImplAttributes.NoInlining) == 0 &&
            AssumeCalls(new(m, h, "")).Any()).ToArray()).Any(h => m != method.M || h != method.H));
}
