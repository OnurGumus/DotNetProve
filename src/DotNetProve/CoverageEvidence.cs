using System.Reflection;
using System.Reflection.Metadata;

// IDs below zero refer to successors of a decision, never to sequence
// points. They share the same path feasibility checks and width policy.
sealed record CoverageBranch(int Id, int Point, int Pc, int Destination, bool Unmapped);
sealed record BranchResult(string file, int? line, int offset, int destination, bool covered, int[] checks);
sealed record CoverageCount(int covered, int total)
{
    public decimal? percent => total == 0 ? null : 100m * covered / total;
    public override string ToString() => total == 0 ? "-" : $"{covered}/{total}";
}

sealed record MutationScore(int killed, int survived, int uncovered, int equivalent, int inconclusive)
{
    public decimal? percent => killed + survived + uncovered == 0 ? null :
        100m * killed / (killed + survived + uncovered);
}

sealed record MethodEvidence(CoverageMethod metric, SourceSpan source, bool publicApi, bool limited,
    CoverageCount branches, BranchResult[] outcomes, Dictionary<string, int> guarantees, MutationScore? mutations,
    SourceSpan[] gaps);
sealed record ProofTarget(string method, SourceSpan source, decimal crap, string[] reasons,
    SourceSpan[] gaps, BranchResult[] uncoveredBranches, Dictionary<string, int> guarantees, MutationScore? mutations);

sealed partial class CoverageIndex
{
    readonly List<CoverageBranch> _branches = [];
    readonly Dictionary<(MethodDefinitionHandle, int, int), int> _edges = [];
    readonly Dictionary<MethodDefinitionHandle, List<CoverageBranch>> _byMethod = [];
    readonly Dictionary<MethodDefinitionHandle, int> _complexity = [];
    readonly Dictionary<int, HashSet<int>> _branchChecks = [];
    readonly HashSet<int> _limited = [];
    readonly HashSet<MethodDefinitionHandle> _postconditions = [];
    readonly Dictionary<string, Dictionary<int, HashSet<int>>> _guarantees = [];
    public readonly Dictionary<string, MutationScore> MutationScores = [];
    public object? MutationReport;

    void IndexBranches(Module m, MethodDefinitionHandle h, Dictionary<int, int> offsets)
    {
        var branches = _byMethod[h] = [];
        int[] starts = offsets.Keys.Order().ToArray();
        _complexity[h] = m.Complexity(h, _asyncBodies.GetValueOrDefault(h), (pc, dest) =>
        {
            int i = Array.BinarySearch(starts, pc);
            if (i < 0) i = ~i - 1;
            // A Release switch may precede the first visible point. Keep
            // its outcomes in file totals without blaming the first case.
            if (i >= 0 && _declarations.Contains(offsets[starts[i]])) return;
            int id = ~_branches.Count;
            var branch = new CoverageBranch(id, offsets[starts[Math.Max(i, 0)]], pc, dest, i < 0);
            _edges[(h, pc, dest)] = id;
            _branches.Add(branch);
            branches.Add(branch);
        });
    }

    public bool Edge(MethodDefinitionHandle h, int pc, int dest, out int id) =>
        _edges.TryGetValue((h, pc, dest), out id);

    // A property belongs to the successful root check. An inlined helper
    // contributes only the lines visited by that check, never its entire body.
    IEnumerable<string> Guarantees(ProofResult result, string kind)
    {
        var m = result.Ref.M;
        var h = result.Ref.H;
        if (kind != "symbolic")
        {
            yield return kind;
            if (kind == "NoEscape" && m.HasOwnership(h)) yield return "Ownership";
            yield break;
        }
        foreach (string name in new[] { "Prove", "NoOverflow", "NoThrow", "Throws", "MustThrow", "NoAlloc",
            "EquivalentTo", "Deterministic", "DecisionTable", "StateMachine", "ConcurrentProve" })
            if (m.HasAttribute(h, name + "Attribute")) yield return name;
        if (m.RequiresPurity(h)) yield return "Pure";
        if (m == Target && _postconditions.Contains(h)) yield return "Ensures";
    }

    void RecordGuarantees(ProofResult result, string kind, HashSet<int> ids)
    {
        foreach (string name in Guarantees(result, kind))
        {
            if (!_guarantees.TryGetValue(name, out var widths)) _guarantees[name] = widths = [];
            if (!widths.TryGetValue(result.Width, out var points)) widths[result.Width] = points = [];
            points.UnionWith(ids);
        }
    }

    bool CoveredEdge(CoverageBranch b)
    {
        var at = Points[b.Point];
        return Proved(b.Id) && (b.Unmapped || !Failed((at.file, at.line)));
    }

    CoverageCount Branches(IEnumerable<CoverageBranch> branches)
    {
        int total = 0, covered = 0;
        foreach (var branch in branches)
        {
            total++;
            if (CoveredEdge(branch)) covered++;
        }
        return new(covered, total);
    }

    MethodEvidence Evidence(MethodDefinitionHandle h, CoverageMethod metric, int[] ids, CoverageBranch[] branches)
    {
        var md = Target.R.GetMethodDefinition(h);
        bool visible = (md.Attributes & MethodAttributes.MemberAccessMask) == MethodAttributes.Public;
        for (var owner = md.GetDeclaringType(); visible && !owner.IsNil; owner = Target.R.GetTypeDefinition(owner).GetDeclaringType())
            visible = (Target.R.GetTypeDefinition(owner).Attributes & TypeAttributes.VisibilityMask)
                is TypeAttributes.Public or TypeAttributes.NestedPublic;
        var guarantees = new Dictionary<string, int>();
        foreach (var (name, widths) in _guarantees.OrderBy(p => p.Key, StringComparer.Ordinal))
        {
            int count = CountLines(ids, id => _widths.All(w => widths.TryGetValue(w, out var hits) && hits.Contains(id))).Covered;
            if (count > 0) guarantees[name] = count;
        }
        var gaps = ids.Where(id => !Proved(id) || Failed((Points[id].file, Points[id].line)))
            .Select(id => Points[id]).DistinctBy(at => (at.file, at.line)).ToArray();
        return new(metric, Points[ids[0]], visible, ids.Any(id => _limited.Contains(id) && !Proved(id)),
            Branches(branches), branches.Select(b => new BranchResult(Points[b.Point].file, b.Unmapped ? null : Points[b.Point].line, b.Pc, b.Destination,
                CoveredEdge(b), _branchChecks.GetValueOrDefault(b.Id)?.Order().ToArray() ?? [])).ToArray(),
            guarantees, MutationScores.GetValueOrDefault(metric.method), gaps);
    }

    public static ProofTarget[] Prioritize(IEnumerable<MethodEvidence> methods, int limit)
    {
        var candidates = new List<(int Tier, ProofTarget Target)>();
        foreach (var m in methods)
        {
            List<string> reasons = [];
            if (m.mutations is { survived: > 0 } score) reasons.Add($"{score.survived} surviving mutations");
            if (m.mutations is { uncovered: > 0 } gaps) reasons.Add($"{gaps.uncovered} mutations without an eligible spec");
            if (m.publicApi && m.metric.covered == 0) reasons.Add("Public API without unconditional line coverage");
            if (m.limited) reasons.Add("Conditional or bounded evidence");
            int missing = m.branches.total - m.branches.covered;
            if (missing > 0) reasons.Add(missing == 1 ? "1 uncovered branch outcome" : $"{missing} uncovered branch outcomes");
            if (m.gaps.Length > 0) reasons.Add(m.gaps.Length == 1 ? "1 uncovered line" : $"{m.gaps.Length} uncovered lines");
            if (m.mutations is { inconclusive: > 0 } unknown) reasons.Add($"{unknown.inconclusive} inconclusive mutations");
            if (reasons.Count == 0) continue;
            int tier = m.mutations is { survived: > 0 } ? 0 : m.publicApi && m.metric.covered == 0 ? 1 : 2;
            candidates.Add((tier, new(m.metric.method, m.source, m.metric.crap, reasons.ToArray(),
                m.gaps, m.outcomes.Where(b => !b.covered).ToArray(), m.guarantees, m.mutations)));
        }
        return candidates.OrderBy(c => c.Tier).ThenByDescending(c => c.Target.crap)
            .ThenByDescending(c => c.Target.reasons.Length).ThenBy(c => c.Target.method, StringComparer.Ordinal)
            .Take(limit).Select(c => c.Target).ToArray();
    }
}
