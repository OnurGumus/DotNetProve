using System.Collections.Immutable;

// Keep a short, freshly allocated list of structs concrete through branches.
// A memory version identifies the whole list, including its count. Unknown
// versions (joins, other writes) fall back to the normal byte model.
sealed class ListPartitions(int region, string empty, IEnumerable<string> tests)
{
    const int MaxVersions = 32;
    readonly Dictionary<string, Val> _counts = new() { [empty] = Smt.Const(0, 32) };
    public string Guard { get; } = $"(and {string.Join(" ", tests)})";
    public bool HasWrites => _counts.Count > 1;

    public Val? Count(int id, ImmutableDictionary<int, string> memory) =>
        id == region && memory.TryGetValue(id, out var version) ? _counts.GetValueOrDefault(version) : null;

    public void Remember(int id, ImmutableDictionary<int, string> memory, Val count)
    {
        if (id == region && count is { Width: 32, K: not null } && _counts.Count < MaxVersions)
            _counts[memory[id]] = count;
    }

    public string Key(ImmutableDictionary<int, string> memory) =>
        memory.TryGetValue(region, out var version) && _counts.ContainsKey(version) ? "|" + version : "";
}

sealed partial class Proof
{
    // Short-circuit evaluation can hide constant factors behind path merges.
    // Split on equalities seen before construction. Every goal must also
    // hold on the complement. Keep the original query for all other answers,
    // including counterexamples and timeouts in either half.
    string? ListProofs(ListPartitions cases, ProductQuery arithmetic, string defs, List<int> sites,
        int seconds, string inputs, Dictionary<int, (string Answer, string Model)> answers)
    {
        string words = arithmetic.Materialize(defs);
        var other = Ask(words + $"(assert (not {cases.Guard}))\n", sites, ProductQuery.Check,
            Math.Min(seconds, 2), inputs, out var error);
        if (error != null) return error;
        var remaining = sites.Where(i => other[i].Answer == "unsat").ToList();
        if (remaining.Count == 0) return null;
        var trial = Ask(words + $"(assert {cases.Guard})\n", remaining, ProductQuery.Check,
            Math.Min(seconds, 4), inputs, out error);
        if (error != null) return error;
        foreach (var (i, result) in trial)
            if (result.Answer == "unsat") answers[i] = result;
        return null;
    }
}
