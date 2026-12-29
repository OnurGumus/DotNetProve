using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Security.Cryptography;

// Where a contract call in a compiled F# method came from. Unknown means
// that the source was not available, or that its text doesn't settle it.
enum ClauseOrigin { Written, Inlined, Unknown }

// F# methods whose contract calls a Release build can copy, by the called
// member. A wrapper only passes its argument on (let inline requires c =
// Contract.Requires c), so its caller may well have written the condition.
// Types are the simple names that belong to some other type as well, and
// Methods counts the methods that share a wrapper's name.
sealed record ClauseHelpers(Dictionary<string, HashSet<(Module, MethodDefinitionHandle)>> Copied, Dictionary<string, HashSet<string>> Wrappers,
    HashSet<string> Types, Dictionary<string, int> Methods);

// What a clause looks like in source: its member on one of these types.
// A wrapper's name may also stand for it. Unique means that no other method
// in the program has that name.
sealed record ClauseNames(string Member, IReadOnlyCollection<string> Types, IReadOnlyCollection<(string Name, bool Unique)> Wrappers);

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

    // Each place inside a source range that may name the clause. Certain ones
    // write out its type (Contract.Requires), or call a wrapper whose name
    // means nothing else in the file.
    public static IEnumerable<(int Line, int Column, bool Certain)> Uses(string[] lines, SourceSpan span, ClauseNames names)
    {
        foreach (var (line, column) in Uses(lines, span, names.Member))
            yield return (line, column, Qualifier(lines[line - 1], column - 1) is { Length: > 0 } type
                && names.Types.Any(t => t == type || t.EndsWith("." + type, StringComparison.Ordinal)) && !Rebound(lines, type[(type.LastIndexOf('.') + 1)..])
                && !InFunction(line, column));
        foreach (var (name, unique) in names.Wrappers)
            foreach (var (line, column) in Uses(lines, span, name))
                yield return (line, column, unique && (column == 1 || lines[line - 1][column - 2] != '.')
                    && OnlyCalled(lines, name) && !InFunction(line, column));

        // A function body here compiles to a method of its own.
        bool InFunction(int line, int column) => new[] { "fun", "function", "lazy" }
            .Any(word => Uses(lines, span with { endLine = line, endColumn = column }, word).Any());
    }

    // Whether the file only ever applies the name to a parenthesized argument.
    static bool OnlyCalled(string[] lines, string name) => !Rebound(lines, name) &&
        Uses(lines, new("", 1, 1, lines.Length, lines[^1].Length + 1), name)
            .All(use => lines[use.Line - 1][(use.Column - 1 + name.Length)..].TrimStart().StartsWith('('));

    // The dotted name written before a member.
    static string Qualifier(string text, int member)
    {
        if (member == 0 || text[member - 1] != '.') return "";
        int start = member - 1;
        while (start > 0 && (Name(text[start - 1]) || text[start - 1] == '.')) start--;
        string type = text[start..(member - 1)];
        return type.StartsWith("global.", StringComparison.Ordinal) ? type["global.".Length..] : type;
    }

    // An abbreviation, an extension, a parameter or a local value can reuse
    // the name. A binding ends at its = and an attribute ([<Prove>]) starts
    // the next one.
    static bool Rebound(string[] lines, string name) => System.Text.RegularExpressions.Regex.IsMatch(string.Join('\n', lines),
        @"\b(type|module|and|let|use|as|fun|for)\b[^=.\[]*(?<![\w.])" + name + @"\b(?!\s*\.)");

    // Whether the source range itself raises an exception.
    public static bool Throws(string[] lines, SourceSpan span) =>
        new[] { "raise", "failwith", "failwithf", "invalidArg", "invalidOp", "nullArg", "reraise", "rethrow" }.Any(word => Uses(lines, span, word).Any());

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
    // The answers depend only on the assemblies read, so proofs share them.
    public readonly System.Collections.Concurrent.ConcurrentDictionary<MethodDefinitionHandle, Dictionary<int, ClauseOrigin>> KnownOrigins = new();

    // The compiler gives code copied from a helper the location of the call
    // it replaced. A copied clause is not named at its own location.
    public Dictionary<int, ClauseOrigin> ClauseOrigins(MethodDefinitionHandle h, IReadOnlyList<int> calls, ClauseNames names)
    {
        var unknown = calls.ToDictionary(c => c, _ => ClauseOrigin.Unknown);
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
                .Select(p => FSharpText.Uses(lines, Span(p), names).ToHashSet()).FirstOrDefault(found => found.Count != 0) ?? [];
        }
        return calls.ToDictionary(c => c, c =>
        {
            if (claims[c].Count == 0) return ClauseOrigin.Inlined;
            // A copy inside the argument of a written clause shares its range,
            // and nothing tells those calls apart. Its caller must meet a
            // copied Requires, so treat both that way. An Ensures would be
            // dropped instead, so keep both.
            var rivals = claims.Values.Where(other => other.Overlaps(claims[c])).ToArray();
            if (rivals.Length > rivals.SelectMany(r => r).Distinct().Count())
                return names.Member == "Ensures" ? ClauseOrigin.Unknown : ClauseOrigin.Inlined;
            return claims[c].All(use => use.Certain) ? ClauseOrigin.Written : ClauseOrigin.Unknown;
        });
        static bool Contains(SourceSpan outer, SourceSpan inner) =>
            (outer.line, outer.column).CompareTo((inner.line, inner.column)) <= 0 &&
            (outer.endLine, outer.endColumn).CompareTo((inner.endLine, inner.endColumn)) >= 0;
    }

    static SourceSpan Span(SequencePoint p) => new("", p.StartLine, p.StartColumn, p.EndLine, p.EndColumn);

    // Whether the method's own source raises the exception thrown here.
    public bool WritesThrow(MethodDefinitionHandle h, int pc)
    {
        if (SpanAt(h, 0) is null || _pdb is not { } pdb) return false;
        var point = pdb.GetMethodDebugInformation(h.ToDebugInformationHandle()).GetSequencePoints()
            .Where(p => !p.IsHidden && p.Offset <= pc).OrderBy(p => p.Offset).LastOrDefault();
        return !point.Document.IsNil && Source(pdb, point.Document) is { } lines && FSharpText.Throws(lines, Span(point));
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

    readonly Dictionary<DocumentHandle, string> _sourcePaths = new();
    string SourcePath(MetadataReader pdb, DocumentHandle handle)
    {
        lock (_metadataLock)
        {
            if (_sourcePaths.TryGetValue(handle, out var cached)) return cached;
            var document = pdb.GetDocument(handle);
            string name = pdb.GetString(document.Name);
            // Leave real paths alone. For PathMap use the same checksum
            // check as clause recovery, never a file name match alone.
            if (!File.Exists(name) && FindSource(document, pdb) is { } source) name = source.Path;
            return _sourcePaths[handle] = name;
        }
    }

    string[]? ReadSource(Document document, MetadataReader pdb)
    {
        if (FindSource(document, pdb) is not { } source) return null;
        using var reader = new StreamReader(new MemoryStream(source.Bytes));
        return FSharpText.Lines(reader.ReadToEnd());
    }

    // Accept only the exact file that was compiled. A deterministic build
    // records /_/src/A.fs, so look for its tail above the assembly as well.
    (string Path, byte[] Bytes)? FindSource(Document document, MetadataReader pdb)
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
                return (path, bytes);
            }
            catch (Exception e) when (e is IOException or UnauthorizedAccessException) { }
        return null;
    }
}

sealed partial class World
{
    public ClauseHelpers? ClauseHelpers;
}

sealed partial class Proof
{
    // The contract member a method calls, if a copy of it would change what
    // the caller's own contract appears to say.
    static string? ClauseOf(Callee? callee)
    {
        if (callee is null) return null;
        if (callee.Key == "Prove::Assume(Boolean)Void") return "Assume";
        string name = Short(callee.Key);
        if (name.StartsWith(ContractType, StringComparison.Ordinal))
            return name[ContractType.Length..] is "Assume" or "Requires" or "Ensures" or "EndContractBlock" ? name[ContractType.Length..] : null;
        return ArgumentGuard(callee) || name == "System.ArgumentOutOfRangeException::ThrowIfNegative" ? name[(name.IndexOf("::", StringComparison.Ordinal) + 2)..] : null;
    }

    List<(string Clause, int Pc, string Type)> Clauses(MethodRef method)
    {
        int rva = method.M.R.GetMethodDefinition(method.H).RelativeVirtualAddress;
        return rva == 0 ? [] : Calls(method.M, method.M.Pe.GetMethodBody(rva).GetILReader())
            .Select(c => (Clause: ClauseOf(c.Target)!, Pc: c.End - 5, Type: c.Target?.Key.Split("::")[0] ?? "")).Where(c => c.Clause != null).ToList();
    }

    // Workers publish one complete scan, so repeating it is harmless.
    ClauseHelpers Helpers()
    {
        if (world.ClauseHelpers is { } known) return known;
        var helpers = new ClauseHelpers(new(), new(), OtherTypes(), new());
        foreach (var m in world.Modules.Where(m => m.R.IsAssembly && m.IsFSharp))
            foreach (var h in m.R.MethodDefinitions)
            {
                var md = m.R.GetMethodDefinition(h);
                if ((md.ImplAttributes & System.Reflection.MethodImplAttributes.NoInlining) != 0) continue;
                var clauses = Clauses(new(m, h, ""));
                if (clauses.Count == 0) continue;
                if (clauses is [("Requires" or "Assume", _, _)] && PassesArgument(m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader()))
                    Add(helpers.Wrappers, clauses[0].Clause, SourceName(m, h));
                else
                    foreach (var (clause, _, _) in clauses) Add(helpers.Copied, clause, (m, h));
            }
        var wrappers = helpers.Wrappers.Values.SelectMany(w => w).ToHashSet();
        if (wrappers.Count != 0)
            foreach (var m in world.Modules)
                foreach (var h in m.R.MethodDefinitions)
                    if (SourceName(m, h) is var name && wrappers.Contains(name))
                        helpers.Methods[name] = helpers.Methods.GetValueOrDefault(name) + 1;
        return world.ClauseHelpers = helpers;

        static string SourceName(Module m, MethodDefinitionHandle h) =>
            m.IsFSharp && m.Attribute(h, "CompilationSourceNameAttribute", out string? source) && source != null
                ? source : m.R.GetString(m.R.GetMethodDefinition(h).Name);
        static void Add<T>(Dictionary<string, HashSet<T>> sets, string clause, T item) =>
            (sets.TryGetValue(clause, out var set) ? set : sets[clause] = []).Add(item);
    }

    // Contract and Prove as an F# source file may mean some other type. The
    // compiler adds Module to a module that shares its name with a type.
    HashSet<string> OtherTypes()
    {
        var names = new HashSet<string>(StringComparer.Ordinal);
        foreach (var m in world.Modules)
            foreach (var h in m.R.TypeDefinitions)
            {
                string name = m.R.GetString(m.R.GetTypeDefinition(h).Name);
                if (m.IsFSharp && name.EndsWith("Module", StringComparison.Ordinal)) name = name[..^6];
                if (name is "Contract" or "Prove" && m.TypeName(h) is not ("Prove" or "System.Diagnostics.Contracts.Contract")
                    && (m == world.Specs || (m.R.GetTypeDefinition(h).Attributes & System.Reflection.TypeAttributes.VisibilityMask) is System.Reflection.TypeAttributes.Public or System.Reflection.TypeAttributes.NestedPublic))
                    names.Add(name);
            }
        return names;
    }

    // Parameters, a constant message and one call, to the clause itself.
    static bool PassesArgument(BlobReader il)
    {
        int calls = 0;
        il.Offset = 0;
        while (il.RemainingBytes > 0)
        {
            int op = il.ReadByte();
            if (op == 0xfe) op = 0xfe00 | il.ReadByte();
            var code = (ILOpCode)op;
            if (code is not (ILOpCode.Nop or ILOpCode.Ret or ILOpCode.Ldstr or ILOpCode.Ldnull or ILOpCode.Call) &&
                IlDecoder.ArgumentLoad(op, 0) < 0) return false;
            if (code == ILOpCode.Call) calls++;
            il.Offset += OperandSize(code);
        }
        return calls == 1;
    }

    // Release F# can copy a helper, or even another spec, into this method.
    ClauseOrigin OriginOf(MethodRef method, int pc)
    {
        if (!method.M.IsFSharp) return ClauseOrigin.Written;
        if (!method.M.KnownOrigins.TryGetValue(method.H, out var origins))
        {
            origins = [];
            foreach (var group in Clauses(method).GroupBy(c => c.Clause))
            {
                var helpers = Helpers();
                // Without the source, only the absence of any candidate settles it.
                bool possible = helpers.Copied.TryGetValue(group.Key, out var copied) && copied.Any(c => c != (method.M, method.H));
                var types = group.Select(c => c.Type).Distinct().Where(t => !helpers.Types.Contains(t[(t.LastIndexOf('.') + 1)..])).ToArray();
                var names = new ClauseNames(group.Key, types, helpers.Wrappers.GetValueOrDefault(group.Key, [])
                    .Select(w => (w, helpers.Methods.GetValueOrDefault(w) == 1)).ToArray());
                var calls = group.Select(c => c.Pc).ToArray();
                foreach (var (at, origin) in possible ? method.M.ClauseOrigins(method.H, calls, names)
                    : calls.ToDictionary(c => c, _ => ClauseOrigin.Written))
                    origins[at] = origin;
            }
            method.M.KnownOrigins[method.H] = origins;
        }
        return origins.GetValueOrDefault(pc, ClauseOrigin.Written);
    }

    bool Copied(MethodRef method, int pc) => OriginOf(method, pc) == ClauseOrigin.Inlined;
}
