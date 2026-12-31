using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using System.Text.Json;

// Read the normal CLI without executing it. Its metadata tokens and IL offsets
// need not match the separate build that contains the contracts.
static class ProductionCallers
{
    record Site(string Caller, int Token, int Offset, ILOpCode Kind, string Source);

    // Group by the responsibility of the helper. Count distinct referencing
    // methods separately from multiple IL sites in the same method.
    static string Area(string name) => name.Split("::")[0] switch
    {
        "StorageLayout" or "StorageLimits" or "MemoryRanges" or "ScalarLayout" or "ByteRanges"
            or "TextMemory" => "Storage",
        "ConstantBits" or "ConstantEvaluator" or "NumericCalls" or "NumericModel" or "OverflowMath"
            or "WordOperations" or "IntegerConversions" or "FloatRules" => "Arithmetic",
        "DotNetProve.Core.SolverRules" or "DotNetProve.Core.SolverProtocol" or "DotNetProve.Core.QueryRules"
            or "DotNetProve.Core.OutcomePolicy" or "QueryPlan" => "Solver",
        "TableRules" => "Collections",
        _ => "Other"
    };

    public static void Write(string path, string report)
    {
        using var json = JsonDocument.Parse(File.ReadAllText(report));
        var root = json.RootElement;
        var errors = root.GetProperty("errors");
        if (errors.GetArrayLength() != 0)
            throw new InvalidDataException($"Contract scan reported errors {errors}");
        var checks = root.GetProperty("contracts");
        int unresolved = checks.EnumerateArray().Count(r => r.GetProperty("status").GetString() == "inconclusive");
        if (unresolved != 0)
            Console.Error.WriteLine($"Excluded {unresolved} inconclusive results across all widths.");
        var clauses = checks.EnumerateArray()
            .Where(r => r.GetProperty("status").GetString() == "uncovered")
            .GroupBy(r => (Method: r.GetProperty("method").GetString(), Site: r.GetProperty("site").GetString()))
            .ToArray();
        // The self helpers currently have unique type-qualified names. Never
        // assign the references of one overload to a different overload.
        var targets = clauses.Select(c => c.Key.Method).Distinct().ToLookup(key => key.Split('(')[0]);
        using var pe = new PEReader(File.OpenRead(path));
        MetadataReader metadata = pe.GetMetadataReader();
        pe.TryOpenAssociatedPortablePdb(path, File.OpenRead, out var provider, out _);
        using var symbols = provider;
        var pdb = symbols?.GetMetadataReader();

        string Owner(TypeDefinitionHandle h)
        {
            var type = metadata.GetTypeDefinition(h);
            string name = metadata.GetString(type.Name);
            if (!type.GetDeclaringType().IsNil) return Owner(type.GetDeclaringType()) + "/" + name;
            return type.Namespace.IsNil ? name : metadata.GetString(type.Namespace) + "." + name;
        }
        string Name(MethodDefinitionHandle h)
        {
            var method = metadata.GetMethodDefinition(h);
            return Owner(method.GetDeclaringType()) + "::" + metadata.GetString(method.Name);
        }
        string Location(MethodDefinitionHandle h, int offset)
        {
            if (pdb == null) return "";
            string location = "";
            foreach (var point in pdb.GetMethodDebugInformation(h).GetSequencePoints())
            {
                if (point.Offset > offset) break;
                if (!point.IsHidden)
                    location = Path.GetFileName(pdb.GetString(pdb.GetDocument(point.Document).Name)) + ":" + point.StartLine;
            }
            return location;
        }

        var definitions = metadata.MethodDefinitions.Where(h => targets.Contains(Name(h))).ToLookup(Name);
        foreach (var group in targets)
            if (group.Count() != 1 || definitions[group.Key].Count() != 1)
                throw new InvalidDataException($"Expected a unique method in both builds for {group.Key}");
        var sites = targets.ToDictionary(t => definitions[t.Key].Single(), _ => new List<Site>());
        foreach (var h in metadata.MethodDefinitions)
        {
            var method = metadata.GetMethodDefinition(h);
            if (method.RelativeVirtualAddress == 0) continue;
            var il = pe.GetMethodBody(method.RelativeVirtualAddress).GetILReader();
            while (il.RemainingBytes > 0)
            {
                int pc = il.Offset;
                int op = il.ReadByte();
                if (op == 0xfe) op = 0xfe00 | il.ReadByte();
                var code = (ILOpCode)op;
                if (code == ILOpCode.Switch) IlDecoder.SkipSwitch(ref il);
                else if (code is ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Ldftn or ILOpCode.Ldvirtftn)
                {
                    var target = MetadataTokens.EntityHandle(il.ReadInt32());
                    if (target.Kind == HandleKind.MethodSpecification)
                        target = metadata.GetMethodSpecification((MethodSpecificationHandle)target).Method;
                    if (target.Kind != HandleKind.MethodDefinition) continue;
                    if (sites.TryGetValue((MethodDefinitionHandle)target, out var references))
                        references.Add(new(Name(h), MetadataTokens.GetToken(h), pc, code, Location(h, pc)));
                }
                else il.Offset += IlDecoder.FixedOperandSize(op);
            }
        }

        Console.Error.WriteLine($"Mapped {clauses.Length} uncovered clauses on {sites.Count} helpers. " +
            $"Found {sites.Values.Sum(list => list.Count)} IL sites. " +
            $"{sites.Values.Count(list => list.Count == 0)} helpers have no static references.");
        static string Quote(string text) => "\"" + text.Replace("\"", "\"\"") + "\"";
        var rows = clauses.Select(group =>
        {
            var method = group.Key.Method;
            var refs = sites[definitions[method.Split('(')[0]].Single()];
            var source = group.First().GetProperty("source");
            string file = source.ValueKind == JsonValueKind.Null ? "" :
                Path.GetFileName(source.GetProperty("file").GetString()) + ":" + source.GetProperty("line");
            string widths = string.Join(",", group.Select(c => c.GetProperty("width").GetInt32()).Order());
            string locations = string.Join(" | ", refs.Select(r =>
                $"{r.Caller} (0x{r.Token:x8}) IL_{r.Offset:x4} {r.Kind} {r.Source}"));
            return new { Area = Area(method), Method = method, group.Key.Site, File = file, Widths = widths,
                Callers = refs.Select(r => r.Token).Distinct().Count(), Sites = refs.Count, Locations = locations };
        }).OrderBy(r => r.Area == "Other").ThenByDescending(r => r.Callers).ThenByDescending(r => r.Sites)
          .ThenBy(r => r.Method, StringComparer.Ordinal).ThenBy(r => r.Site, StringComparer.Ordinal);
        Console.WriteLine("Area,Helper,Ensures,Source,Uncovered widths,Referencing methods,IL sites,Release references");
        foreach (var r in rows)
            Console.WriteLine($"{r.Area},{Quote(r.Method)},{r.Site},{Quote(r.File)},{Quote(r.Widths)},{r.Callers},{r.Sites},{Quote(r.Locations)}");
    }
}
