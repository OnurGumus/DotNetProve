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
    record Site(string Caller, string Assembly, int Token, int Offset, ILOpCode Kind, string Source);

    // Group by the responsibility of the helper. Count distinct referencing
    // methods separately from multiple IL sites in the same method.
    static string Area(string name) => name.Split("::")[0] switch
    {
        "DotNetProve.Core.StorageLayout" or "DotNetProve.Core.ScalarLayout" or "DotNetProve.Core.TextMemory"
            or "DotNetProve.Core.StorageLimits" or "DotNetProve.Core.ByteRanges"
            or "DotNetProve.Core.MemoryRanges" or "DotNetProve.Core.InitializerRules"
            or "DotNetProve.Core.PrimitiveRules" => "Storage",
        "DotNetProve.Core.ConstantBits" or "DotNetProve.Core.ConstantEvaluator"
            or "DotNetProve.Core.NumericCalls" or "DotNetProve.Core.NumericModel" or "DotNetProve.Core.OverflowMath"
            or "DotNetProve.Core.SymbolicRules" or "DotNetProve.Core.WordShifts"
            or "DotNetProve.Core.WordOperations" or "DotNetProve.Core.IntegerConversions" or "DotNetProve.Core.FloatRules" => "Arithmetic",
        "DotNetProve.Core.SolverRules" or "DotNetProve.Core.SolverProtocol" or "DotNetProve.Core.QueryRules"
            or "DotNetProve.Core.OutcomePolicy" or "DotNetProve.Core.QueryPlan" => "Solver",
        "DotNetProve.Core.TimeRules" => "Time",
        "DotNetProve.Core.TypeNames" or "World" => "Type names",
        "DotNetProve.Core.TableRules" => "Collections",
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
        var sites = targets.ToDictionary(t => t.Key, _ => new List<Site>());
        var definitions = new HashSet<string>();
        Scan(path, sites, definitions);
        Scan(Path.Combine(Path.GetDirectoryName(path), "DotNetProve.Core.dll"), sites, definitions);
        foreach (var group in targets)
            if (group.Count() != 1 || !definitions.Contains(group.Key))
                throw new InvalidDataException($"Expected a unique method in both builds for {group.Key}");

        Console.Error.WriteLine($"Mapped {clauses.Length} uncovered clauses on {sites.Count} helpers. " +
            $"Found {sites.Values.Sum(list => list.Count)} IL sites. " +
            $"{sites.Values.Count(list => list.Count == 0)} helpers have no static references.");
        static string Quote(string text) => "\"" + text.Replace("\"", "\"\"") + "\"";
        var rows = clauses.Select(group =>
        {
            var method = group.Key.Method;
            var refs = sites[method.Split('(')[0]];
            var source = group.First().GetProperty("source");
            string file = source.ValueKind == JsonValueKind.Null ? "" :
                Path.GetFileName(source.GetProperty("file").GetString()) + ":" + source.GetProperty("line");
            string widths = string.Join(",", group.Select(c => c.GetProperty("width").GetInt32()).Order());
            string locations = string.Join(" | ", refs.Select(r =>
                $"{r.Caller} (0x{r.Token:x8}) IL_{r.Offset:x4} {r.Kind} {r.Source}"));
            return new { Area = Area(method), Method = method, group.Key.Site, File = file, Widths = widths,
                Callers = refs.Select(r => (r.Assembly, r.Token)).Distinct().Count(), Sites = refs.Count, Locations = locations };
        }).OrderBy(r => r.Area == "Other").ThenByDescending(r => r.Callers).ThenByDescending(r => r.Sites)
          .ThenBy(r => r.Method, StringComparer.Ordinal).ThenBy(r => r.Site, StringComparer.Ordinal);
        Console.WriteLine("Area,Helper,Ensures,Source,Uncovered widths,Referencing methods,IL sites,Release references");
        foreach (var r in rows)
            Console.WriteLine($"{r.Area},{Quote(r.Method)},{r.Site},{Quote(r.File)},{Quote(r.Widths)},{r.Callers},{r.Sites},{Quote(r.Locations)}");
    }

    static void Scan(string path, Dictionary<string, List<Site>> sites, HashSet<string> definitions)
    {
        using var pe = new PEReader(File.OpenRead(path));
        MetadataReader metadata = pe.GetMetadataReader();
        string assembly = metadata.GetString(metadata.GetAssemblyDefinition().Name);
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

        // A call across the project boundary uses a MemberRef. Resolve only
        // top-level types in our F# library, never a namesake in another DLL.
        string Target(EntityHandle target)
        {
            if (target.Kind == HandleKind.MethodDefinition)
                return Name((MethodDefinitionHandle)target);
            if (target.Kind != HandleKind.MemberReference) return null;
            var member = metadata.GetMemberReference((MemberReferenceHandle)target);
            if (member.Parent.Kind != HandleKind.TypeReference) return null;
            var type = metadata.GetTypeReference((TypeReferenceHandle)member.Parent);
            if (type.ResolutionScope.Kind != HandleKind.AssemblyReference) return null;
            var reference = metadata.GetAssemblyReference((AssemblyReferenceHandle)type.ResolutionScope);
            if (!metadata.StringComparer.Equals(reference.Name, "DotNetProve.Core")) return null;
            return $"{metadata.GetString(type.Namespace)}.{metadata.GetString(type.Name)}::{metadata.GetString(member.Name)}";
        }

        foreach (var h in metadata.MethodDefinitions)
        {
            string caller = Name(h);
            if (sites.ContainsKey(caller) && !definitions.Add(caller))
                throw new InvalidDataException($"Ambiguous Release method {caller}");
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
                    if (Target(target) is { } name && sites.TryGetValue(name, out var references))
                        references.Add(new(caller, assembly, MetadataTokens.GetToken(h), pc, code, Location(h, pc)));
                }
                else il.Offset += DecodeRules.FixedOperandSize(op);
            }
        }
    }
}
