using System.Reflection.Metadata;
using System.Diagnostics;

// One worker owns a solver. Start a fresh profile for each method and width,
// retaining the work of earlier passes only when rechecking the same result.
sealed record CheckProfile
{
    long solverTicks, inferenceTicks, executionTicks;
    int solverCalls;

    // A solver call can be nested inside symbolic execution. Subtract
    // all completed inner intervals, including on cancellation.
    public enum Phase { Symbolic, LoopInference, Solver }
    long Clock => Stopwatch.GetTimestamp() - solverTicks - inferenceTicks - executionTicks;
    public readonly struct Interval(CheckProfile profile, Phase phase) : IDisposable
    {
        readonly long start = profile.Clock;
        public void Dispose()
        {
            long ticks = profile.Clock - start;
            switch (phase)
            {
                case Phase.Symbolic: profile.executionTicks += ticks; break;
                case Phase.LoopInference: profile.inferenceTicks += ticks; break;
                case Phase.Solver: profile.solverTicks += ticks; profile.solverCalls++; break;
            }
        }
    }

    public Interval Measure(Phase phase) => new(this, phase);

    public bool BudgetExpired;
    int visits, peakStates, offset;
    MethodRef? repeated;

    public void Visit(MethodRef method, int pc, int count, int states)
    {
        peakStates = Math.Max(peakStates, states);
        if (count <= 1 || count <= visits) return;
        visits = count;
        repeated = method;
        offset = pc;
    }

    // Count symbolic expansions, not calls at run time. A helper called at
    // several sites can be expensive even when no single IL offset is hot.
    Dictionary<MethodRef, int>? inlined;
    public CheckProfile NextPass() => this with { inlined = inlined == null ? null : new(inlined) };

    public void Inline(MethodRef method)
    {
        inlined ??= new();
        inlined[method] = inlined.GetValueOrDefault(method) + 1;
    }

    IEnumerable<KeyValuePair<MethodRef, int>> Frequent() =>
        inlined == null ? [] : inlined.Where(pair => pair.Value > 1)
            .OrderByDescending(pair => pair.Value).ThenByDescending(pair => BodyBytes(pair.Key))
            .ThenBy(pair => pair.Key.Key, StringComparer.Ordinal).Take(3);

    static int BodyBytes(MethodRef method)
    {
        int address = method.M.R.GetMethodDefinition(method.H).RelativeVirtualAddress;
        return address == 0 ? 0 : method.M.Pe.GetMethodBody(address).GetILReader().Length;
    }

    public string ContractHint()
    {
        var names = Frequent().Select(pair => $"{pair.Key.Key[..pair.Key.Key.IndexOf('(')]} ({pair.Value} times)").ToArray();
        return names.Length == 0 ? "" : ". Repeatedly inlined " + string.Join(", ", names)
            + ". Consider an Ensures on a helper so callers can use its contract.";
    }

    static double Ms(long ticks) => Math.Round(ticks * 1000.0 / Stopwatch.Frequency, 3);

    public object Report() => new
    {
        budgetExpired = BudgetExpired, solverCalls, solverMs = Ms(solverTicks),
        loopInferenceMs = Ms(inferenceTicks), symbolicMs = Ms(executionTicks),
        peakStates,
        inlinedHelpers = Frequent().Select(pair => new { method = pair.Key.Key, count = pair.Value }).ToArray(),
        mostVisited = repeated == null ? null : new { method = repeated.Key, il = $"IL_{offset:x4}", visits }
    };
}
