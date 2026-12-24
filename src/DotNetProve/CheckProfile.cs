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

    static double Ms(long ticks) => Math.Round(ticks * 1000.0 / Stopwatch.Frequency, 3);

    public object Report() => new
    {
        budgetExpired = BudgetExpired, solverCalls, solverMs = Ms(solverTicks),
        loopInferenceMs = Ms(inferenceTicks), symbolicMs = Ms(executionTicks),
        peakStates,
        mostVisited = repeated == null ? null : new { method = repeated.Key, il = $"IL_{offset:x4}", visits }
    };
}
