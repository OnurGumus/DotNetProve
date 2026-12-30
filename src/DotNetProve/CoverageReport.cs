using System.Reflection.Metadata;
using System.Reflection.PortableExecutable;
using System.Security.Cryptography;

sealed partial class Module
{
    bool Excluded(CustomAttributeHandleCollection attributes) =>
        Has(attributes, "System.Diagnostics.CodeAnalysis.ExcludeFromCodeCoverageAttribute", exact: true);

    // Keep exclusions out of proof selection. Even an excluded method can
    // fail a check or establish a guarantee used by a measured caller.
    HashSet<MethodDefinitionHandle> CoverageExclusions(Proof probe, Dictionary<MethodDefinitionHandle, MethodDefinitionHandle> kickoffs)
    {
        HashSet<MethodDefinitionHandle> excluded = [];
        foreach (var handle in R.TypeDefinitions)
        {
            var type = R.GetTypeDefinition(handle);
            bool skip = false;
            for (var owner = handle; !owner.IsNil; owner = R.GetTypeDefinition(owner).GetDeclaringType())
                if (Excluded(R.GetTypeDefinition(owner).GetCustomAttributes())) { skip = true; break; }
            foreach (var h in type.GetMethods())
                if (skip || Excluded(R.GetMethodDefinition(h).GetCustomAttributes())) excluded.Add(h);
            if (skip) continue;
            foreach (var h in type.GetProperties())
            {
                var property = R.GetPropertyDefinition(h);
                if (!Excluded(property.GetCustomAttributes())) continue;
                var accessors = property.GetAccessors();
                excluded.Add(accessors.Getter);
                excluded.Add(accessors.Setter);
                excluded.UnionWith(accessors.Others);
            }
            foreach (var h in type.GetEvents())
            {
                var ev = R.GetEventDefinition(h);
                if (!Excluded(ev.GetCustomAttributes())) continue;
                var accessors = ev.GetAccessors();
                excluded.Add(accessors.Adder);
                excluded.Add(accessors.Remover);
                excluded.Add(accessors.Raiser);
                excluded.UnionWith(accessors.Others);
            }
        }
        excluded.Remove(default);
        if (excluded.Count != 0) probe.ExcludeGenerated(this, kickoffs, excluded);
        return excluded;
    }

    // Ignore copies of the tool's marker definitions by exact PDB checksum.
    // A user's unrelated Prove.cs must still count.
    static readonly HashSet<string> MarkerHashes = MarkerChecksums();
    static HashSet<string> MarkerChecksums()
    {
        var hashes = new HashSet<string>();
        foreach (string name in new[] { "Prove.cs", "Prove.fs" })
        {
            using var source = typeof(Module).Assembly.GetManifestResourceStream(name);
            if (source == null) continue;
            using var buffer = new MemoryStream();
            source.CopyTo(buffer);
            var bytes = buffer.ToArray();
            hashes.Add(Convert.ToHexString(SHA256.HashData(bytes)));
            hashes.Add(Convert.ToHexString(SHA1.HashData(bytes)));
        }
        return hashes;
    }

    // Older copies have different checksums. Only recognize their marker
    // types in a matching source document with the original generator header.
    bool LegacyMarkers(MetadataReader pdb, DocumentHandle handle)
    {
        var doc = pdb.GetDocument(handle);
        if (Path.GetFileName(pdb.GetString(doc.Name)) is not ("Prove.cs" or "Prove.fs") ||
            FindSource(doc, pdb) is not { } source) return false;
        using var reader = new StreamReader(new MemoryStream(source.Bytes));
        return reader.ReadLine()?.StartsWith("// The marks dotnet-prove looks for, by name:", StringComparison.Ordinal) == true;
    }

    bool MarkerType(MethodDefinitionHandle h)
    {
        var owner = R.GetMethodDefinition(h).GetDeclaringType();
        string name = TypeName(owner);
        string outer = name.Split('/', 2)[0];
        return name is "Prove" or "CellSet" || name.StartsWith("Prove/", StringComparison.Ordinal)
            // F# moves local functions from the legacy Prove.fs into generated module types.
            || IsFSharp && outer.EndsWith(">.$Prove", StringComparison.Ordinal)
                && (name.StartsWith("<StartupCode$", StringComparison.Ordinal) || name.StartsWith("<TopLevelFunctions$", StringComparison.Ordinal))
            || name.EndsWith("Attribute", StringComparison.Ordinal) && TypeName(R.GetTypeDefinition(owner).BaseType) == "System.Attribute";
    }

    // Count decisions in emitted IL. A switch can have repeated destinations
    // and holes that lead to the default (fall-through) successor.
    public int Complexity(MethodDefinitionHandle h, AsyncCoverage? asyncBody, Action<int, int> edge)
    {
        int rva = R.GetMethodDefinition(h).RelativeVirtualAddress;
        if (rva == 0) return 1;
        var body = Pe.GetMethodBody(rva);
        int count = 1 + body.ExceptionRegions.Count(r => r.Kind is ExceptionRegionKind.Catch or ExceptionRegionKind.Filter);
        // The outer catch delivers exceptions to the task builder. Count
        // explicit user handlers and only decisions in visible async code.
        if (asyncBody != null && body.ExceptionRegions.Any(r => r.Kind == ExceptionRegionKind.Catch)) count--;
        bool Hidden(int pc) => asyncBody != null && (asyncBody.AwaiterTests.Contains(pc)
            || asyncBody.Hidden.Any(range => pc >= range.Start && pc < range.End));
        var il = body.GetILReader();
        while (il.RemainingBytes > 0)
        {
            int pc = il.Offset;
            int op = il.ReadByte();
            if (op == 0xfe) op = 0xfe00 | il.ReadByte();
            if (op == (int)ILOpCode.Switch)
            {
                IlDecoder.ReadSwitch(ref il, out int end);
                if (Hidden(pc)) { il.Offset = end; continue; }
                HashSet<int> targets = [end];
                while (il.Offset < end)
                    targets.Add(InstructionStream.Target(end, il.ReadInt32(), il.Length));
                count += targets.Count - 1;
                if (targets.Count > 1)
                    foreach (int target in targets.Order()) edge(pc, target);
            }
            else if (IlRules.DirectBranch(op) && IlRules.FallsThrough(op))
            {
                int delta = InstructionSemantics.ShortBranch(op) ? il.ReadSByte() : il.ReadInt32();
                if (Hidden(pc)) continue;
                count++;
                if (delta == 0) continue;
                edge(pc, il.Offset);
                edge(pc, InstructionStream.Target(il.Offset, delta, il.Length));
            }
            else il.Offset += InstructionStream.Operand((ushort)op);
        }
        return count;
    }
}

sealed partial class Proof
{
    // A lambda or local function can live on a compiler-generated sibling
    // type. Only drop it if every source caller is excluded.
    public void ExcludeGenerated(Module m, Dictionary<MethodDefinitionHandle, MethodDefinitionHandle> kickoffs,
        HashSet<MethodDefinitionHandle> excluded)
    {
        var generated = m.R.MethodDefinitions.Where(h => !excluded.Contains(h))
            .Select(h => world.Resolve(m, h).RequireDefinition()).Where(CompilerName).ToArray();
        if (generated.Length == 0) return;
        var (methods, types) = Uses(m);
        // Resolve ownership through MoveNext and through cycles of local
        // functions. A recursive helper is not its own source caller.
        var children = new Dictionary<MethodDefinitionHandle, List<MethodDefinitionHandle>>();
        foreach (var method in generated)
        {
            void Link(MethodDefinitionHandle parent)
            {
                if (!children.TryGetValue(parent, out var list)) children[parent] = list = [];
                list.Add(method.H);
            }
            if (kickoffs.TryGetValue(method.H, out var kickoff)) Link(kickoff);
            else
            {
                var owner = m.R.GetMethodDefinition(method.H).GetDeclaringType();
                foreach (var parent in methods.GetValueOrDefault(method) ?? types.GetValueOrDefault(owner) ?? [])
                    Link(parent.H);
            }
        }
        HashSet<MethodDefinitionHandle> Descendants(IEnumerable<MethodDefinitionHandle> roots)
        {
            var pending = new Queue<MethodDefinitionHandle>(roots);
            HashSet<MethodDefinitionHandle> reached = [];
            while (pending.TryDequeue(out var parent))
                if (children.TryGetValue(parent, out var next))
                    foreach (var child in next)
                        if (reached.Add(child)) pending.Enqueue(child);
            return reached;
        }
        var candidates = Descendants(excluded);
        if (candidates.Count == 0) return;
        var shared = Descendants(children.Keys.Where(h => !excluded.Contains(h) && !candidates.Contains(h)));
        excluded.UnionWith(candidates.Except(shared));
    }

    // The spec can be excluded from measurement or live in a separate assembly.
    public bool HasPostcondition(MethodRef method) =>
        Clauses(method).Any(c => c.Clause == "Ensures" && !Copied(method, c.Pc));

    // Exclude declaration-only points, even without the source text. If
    // executable IL follows within the same point, keep it in the denominator.
    public IEnumerable<int> Declarations(Module m, MethodDefinitionHandle h, Dictionary<int, int> offsets)
    {
        foreach (var (clause, pc, _) in Clauses(new(m, h, "")))
        {
            if (clause is not ("Requires" or "Ensures" or "Assume") || !offsets.ContainsKey(pc + 5)) continue;
            int start = offsets.Keys.Where(offset => offset <= pc).DefaultIfEmpty(-1).Max();
            if (start >= 0) yield return offsets[start];
        }
    }
}

sealed record CoverageMethod(string method, int covered, int lines, int complexity, decimal crap, int conditional, int bounded);
sealed record CoverageModule(string name, int covered, int lines, decimal lineCoverage, CoverageMethod worstMethod,
    CoverageCount branches, CoverageCount? changedLines, CoverageCount? changedBranches, int conditional, int bounded);

sealed record CoverageSummary(int covered, int lines, decimal? lineCoverage, decimal? maxCrap,
    CoverageModule[] modules, List<string> violations, CoverageCount branches, CoverageCount? changedLines,
    CoverageCount? changedBranches, List<MethodEvidence> methods, int conditional, int bounded)
{
    public List<string> regressions { get; set; } = [];
    public void Print(string assembly, bool msbuild, bool combined)
    {
        static string Limited(int conditional, int bounded) =>
            (conditional == 0 ? "" : $" ({conditional} conditional)") +
            (bounded == 0 ? "" : $" ({bounded} bounded)");

        Console.WriteLine($"Proof coverage for {assembly}");
        if (lines == 0) Console.WriteLine("Unavailable: no eligible mapped lines. Check the portable PDB and exclusions.");
        else
        {
            Console.WriteLine("   Lines     Covered   Branches   Max CRAP   Module and highest-scoring method");
            foreach (var m in modules)
            {
                Console.WriteLine(FormattableString.Invariant(
                    $"{m.covered,4}/{m.lines,-5} {m.lineCoverage,7:0.00}% {m.branches,10} {m.worstMethod.crap,10:0.00}   {m.worstMethod.method} (CC {m.worstMethod.complexity}){Limited(m.conditional, m.bounded)}"));
                if (m.changedLines is { total: > 0 } diff)
                    Console.WriteLine(FormattableString.Invariant($"    Changed lines {diff} ({diff.percent:0.00}%), branches {m.changedBranches}"));
            }
            Console.WriteLine(FormattableString.Invariant(
                $"{covered,4}/{lines,-5} {lineCoverage,7:0.00}% {branches,10} {maxCrap,10:0.00}   Total{Limited(conditional, bounded)}"));
            if (changedLines != null) Console.WriteLine($"Changed lines {changedLines}, branches {changedBranches}");
            Console.WriteLine("Method coverage by check (unconditional lines)");
            foreach (var m in methods)
            {
                var metric = m.metric;
                string properties = string.Join(", ", m.guarantees.Select(g => $"{g.Key} {g.Value}/{metric.lines}"));
                string score = "";
                if (combined)
                {
                    score = "  mutations n/a";
                    if (m.mutations is { } stats)
                    {
                        if (stats.percent is decimal p) score = FormattableString.Invariant($"  mutations {p:0.##}%");
                        score += $" ({stats.killed} killed, {stats.survived} survived, {stats.uncovered} uncovered, {stats.equivalent} equivalent, {stats.inconclusive} inconclusive)";
                    }
                }
                Console.WriteLine(FormattableString.Invariant(
                    $"  {metric.method}  lines {metric.covered}/{metric.lines}{Limited(metric.conditional, metric.bounded)}  branches {m.branches}  CRAP {metric.crap:0.00}  {properties}{score}"));
            }
        }
        foreach (var change in regressions.Except(violations)) Console.WriteLine("Regression: " + change);
        foreach (string violation in violations)
            Console.WriteLine((msbuild ? "prove: error PROVE014: " : "FAIL ") + violation);
    }
}

sealed partial class CoverageIndex
{
    (int Covered, int Lines, int Conditional, int Bounded) CountLines(IEnumerable<int> ids, Func<int, bool>? hit = null)
    {
        int covered = 0, lines = 0, conditional = 0, bounded = 0;
        foreach (var group in ids.Where(i => !_declarations.Contains(i)).GroupBy(i => (Points[i].file, Points[i].line)))
        {
            lines++;
            if (Failed(group.Key)) continue;
            if (group.All(hit ?? Proved)) covered++;
            // Classify each whole line once, at the strongest level
            // supported by every point across all requested widths.
            else if (hit == null && group.All(id => Supported(id, false))) conditional++;
            else if (hit == null && group.All(id => Supported(id, true))) bounded++;
        }
        return (covered, lines, conditional, bounded);
    }

    CoverageCount? ChangedLines(IEnumerable<int> ids)
    {
        if (_changed == null) return null;
        var (hits, total, _, _) = CountLines(ids.Where(Changed));
        return new(hits, total);
    }

    static decimal Crap(int complexity, int covered, int lines)
    {
        decimal missed = (decimal)(lines - covered) / lines;
        return complexity + (decimal)complexity * complexity * missed * missed * missed;
    }

    public CoverageSummary Summary(Options options)
    {
        List<CoverageModule> modules = [];
        List<MethodEvidence> methods = [];
        List<string> violations = [];
        var r = Target.R;
        foreach (var group in _methods.GroupBy(pair => r.GetMethodDefinition(SourceMethod(pair.Key)).GetDeclaringType())
            .OrderBy(g => Target.TypeName(g.Key), StringComparer.Ordinal))
        {
            string name = Target.TypeName(group.Key);
            var ids = group.SelectMany(p => p.Value.Values).Where(id => !_declarations.Contains(id)).ToArray();
            var (covered, lines, conditional, bounded) = CountLines(ids);
            if (lines == 0) continue;
            var edges = group.SelectMany(p => _byMethod[p.Key]).ToArray();
            var branches = Branches(edges);
            var changed = ChangedLines(ids);
            var changedEdges = _changed == null ? null : Branches(edges.Where(b => !b.Unmapped && Changed(b.Point)));
            void Check(string what, CoverageCount count, decimal? min)
            {
                if (count.percent is decimal percent && percent < min)
                    violations.Add(FormattableString.Invariant($"{name} {what} coverage {count} ({percent:0.####}%) below {min}%"));
            }
            Check(changed == null ? "line" : "changed line", changed ?? new(covered, lines), options.MinLineCoverage);
            Check(changedEdges == null ? "branch" : "changed branch", changedEdges ?? branches, options.MinBranchCoverage);
            CoverageMethod? worst = null;
            foreach (var method in group.GroupBy(p => SourceMethod(p.Key)))
            {
                var points = method.SelectMany(p => p.Value.Values).Where(id => !_declarations.Contains(id)).ToArray();
                var (hits, total, assumed, limited) = CountLines(points);
                if (total == 0) continue;
                int cc = 1 + method.Sum(p => _complexity[p.Key] - 1);
                decimal score = Crap(cc, hits, total);
                var md = r.GetMethodDefinition(method.Key);
                string key = World.Key(name, r.GetString(md.Name), md.DecodeSignature(new TypeText(Target), null));
                var metric = new CoverageMethod(key, hits, total, cc, score, assumed, limited);
                methods.Add(Evidence(method.Key, metric, points, method.SelectMany(p => _byMethod[p.Key]).ToArray()));
                if (worst == null || score > worst.crap) worst = metric;
                if (options.MaxCrap is decimal max && score > max && points.Any(Changed))
                    violations.Add(FormattableString.Invariant($"{key} CRAP {score:0.####} exceeds {max} (CC {cc}, {hits}/{total} lines)"));
            }
            modules.Add(new(name, covered, lines, 100m * covered / lines, worst!, branches, changed, changedEdges, conditional, bounded));
        }
        var all = Enumerable.Range(0, Points.Count);
        var (allCovered, allLines, allConditional, allBounded) = CountLines(all);
        if (allLines == 0 && (options.MinLineCoverage != null || options.MaxCrap != null ||
            options.MinBranchCoverage != null || options.FailOnRegression))
            violations.Add("Cannot evaluate coverage thresholds without eligible mapped lines.");
        return new(allCovered, allLines, allLines == 0 ? null : 100m * allCovered / allLines,
            modules.Max(m => (decimal?)m.worstMethod.crap), modules.ToArray(), violations, Branches(_branches),
            ChangedLines(all), _changed == null ? null : Branches(_branches.Where(b => !b.Unmapped && Changed(b.Point))), methods, allConditional, allBounded);
    }
}
