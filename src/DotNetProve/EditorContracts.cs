using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

// Retain bindings from the contract discovery pass. A method need not be
// proved to call a method with a contract. Only a failed obligation can
// identify a violated requirement at one of these sites.
sealed record Requirement(MethodRef Callee, int Pc);
readonly record struct SourceSpan(string file, int line, int column, int endLine, int endColumn);

sealed class EditorContracts(Module specs)
{
    readonly HashSet<MethodRef> scanned = [];
    readonly Dictionary<MethodRef, List<(string Kind, int Pc)>> clauses = [];
    readonly Dictionary<MethodRef, List<(MethodDefinitionHandle Caller, int Pc)>> calls = [];

    public bool Begin(MethodRef method)
    {
        lock (scanned) return scanned.Add(method);
    }

    public void Add(MethodRef caller, int pc, Callee target)
    {
        const string prefix = "System.Diagnostics.Contracts.Contract::";
        if (target.Key.StartsWith(prefix, StringComparison.Ordinal))
        {
            var member = target.Key.AsSpan(prefix.Length);
            string? kind = member.StartsWith("Requires(") ? "Requires" : member.StartsWith("Ensures(") ? "Ensures" : null;
            if (kind == null) return;
            lock (clauses)
            {
                if (!clauses.TryGetValue(caller, out var rows)) clauses[caller] = rows = [];
                rows.Add((kind, pc));
            }
        }
        else if (caller.M == specs && target.Def is { } method)
        {
            lock (calls)
            {
                if (!calls.TryGetValue(method, out var sites)) calls[method] = sites = [];
                sites.Add((caller.H, pc));
            }
        }
    }

    public object? Bindings(MethodRef method)
    {
        if (!clauses.TryGetValue(method, out var rows) || !calls.TryGetValue(method, out var sites)) return null;
        var origins = method.M.KnownOrigins.GetValueOrDefault(method.H);
        var conditions = rows.Where(c => origins?.GetValueOrDefault(c.Pc) != ClauseOrigin.Inlined).Select(c => new { kind = c.Kind, pc = c.Pc, at = method.M.SpanAt(method.H, c.Pc) })
            .Where(c => c.at != null).ToList();
        if (conditions.Count == 0) return null;
        var locations = sites.OrderBy(s => MetadataTokens.GetRowNumber(s.Caller)).ThenBy(s => s.Pc)
            .Select(s => new { caller = MetadataTokens.GetRowNumber(s.Caller), pc = s.Pc,
            at = specs.SpanAt(s.Caller, s.Pc) }).Where(s => s.at != null).ToList();
        if (locations.Count == 0) return null;
        var reader = method.M.R;
        var parameters = reader.GetMethodDefinition(method.H).GetParameters().Select(h => reader.GetParameter(h))
            .Where(p => p.SequenceNumber > 0).OrderBy(p => p.SequenceNumber).Select(p => reader.GetString(p.Name));
        return new { conditions, locations, parameters };
    }
}

sealed partial class Module
{
    // Zero compiles its runtime into the application on the dotnet target.
    // Synthesized constructors often have no sequence points. Attribute
    // those to the nearest declaring type with unambiguous source evidence.
    // This affects root selection only. Dependencies are always checked.
    public bool IsZeroLibraryMethod(MethodDefinitionHandle handle, string directory)
    {
        bool InLibrary(string file) => file.StartsWith(directory,
            OperatingSystem.IsWindows() ? StringComparison.OrdinalIgnoreCase : StringComparison.Ordinal);
        if (SourceAt(handle, 0) is { } source) return InLibrary(source.File);
        var method = R.GetMethodDefinition(handle);
        if (_pdb == null || !R.StringComparer.Equals(method.Name, ".ctor")) return false;

        try
        {
            var type = method.GetDeclaringType();
            while (!type.IsNil)
            {
                var definition = R.GetTypeDefinition(type);
                bool found = false;
                foreach (var member in definition.GetMethods())
                    if (SourceAt(member, 0) is { } point)
                    {
                        if (!InLibrary(point.File)) return false;
                        found = true;
                    }
                // Roslyn also records type declarations in documents
                // without any sequence points (TypeDefinitionDocuments).
                foreach (var entry in _pdb.GetCustomDebugInformation(type))
                {
                    var info = _pdb.GetCustomDebugInformation(entry);
                    if (_pdb.GetGuid(info.Kind) != new Guid("932e74bc-dba9-4478-8d46-0f32a7bab3d3")) continue;
                    var docs = _pdb.GetBlobReader(info.Value);
                    while (docs.RemainingBytes > 0)
                    {
                        var doc = _pdb.GetDocument(MetadataTokens.DocumentHandle(docs.ReadCompressedInteger()));
                        if (!InLibrary(_pdb.GetString(doc.Name))) return false;
                        found = true;
                    }
                }
                if (found) return true;
                type = definition.GetDeclaringType();
            }
        }
        catch (BadImageFormatException) { return false; }
        return false;
    }
}
