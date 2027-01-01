using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Security.Cryptography;

// F# methods whose contract calls a Release build can copy, by the called
// member. A wrapper only passes its argument on (let inline requires c =
// Contract.Requires c), so its caller may well have written the condition.
// Types are the simple names that belong to some other type as well, and
// Methods counts the methods that share a wrapper's name.
sealed record ClauseHelpers(Dictionary<string, HashSet<(Module, MethodDefinitionHandle)>> Copied, Dictionary<string, HashSet<string>> Wrappers,
    HashSet<string> Types, Dictionary<string, int> Methods);

sealed partial class Module
{
    readonly Dictionary<DocumentHandle, string[]?> _sources = new();
    // The answers depend only on the assemblies read, so proofs share them.
    public readonly System.Collections.Concurrent.ConcurrentDictionary<MethodDefinitionHandle, Dictionary<int, ClauseOrigin>> KnownOrigins = new();

    // The compiler gives code copied from a helper the location of the call
    // it replaced. A copied clause is not named at its own location.
    public Dictionary<int, ClauseOrigin> ClauseOrigins(MethodDefinitionHandle h, int[] calls, ClauseNames names)
    {
        if (SpanAt(h, 0) is null || _pdb is not { } pdb)
            return calls.ToDictionary(c => c, _ => ClauseOrigin.Unknown);
        var points = pdb.GetMethodDebugInformation(h.ToDebugInformationHandle()).GetSequencePoints();
        return FSharpText.Origins(points, document => Source(pdb, document), calls, names);
    }

    // Whether the method's own source raises the exception thrown here.
    public bool WritesThrow(MethodDefinitionHandle h, int pc)
    {
        if (SpanAt(h, 0) is null || _pdb is not { } pdb) return false;
        var point = pdb.GetMethodDebugInformation(h.ToDebugInformationHandle()).GetSequencePoints()
            .Where(p => !p.IsHidden && p.Offset <= pc).OrderBy(p => p.Offset).LastOrDefault();
        return !point.Document.IsNil && Source(pdb, point.Document) is { } lines && FSharpText.Throws(lines, point);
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
            // Even if the recorded path exists it may name a stale copy.
            // Use the same checksum check as clause recovery.
            if (FindSource(document, pdb) is { } source) name = source.Path;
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
                IlOperands.ArgumentLoad(op, 0) < 0) return false;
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
