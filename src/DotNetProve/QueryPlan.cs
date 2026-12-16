using System;
using System.Diagnostics.Contracts;

// Keep the unlimited timeout and distinguish a retry from a successful proof.
[Pure]
static class QueryPlan
{
    public static int MillisecondBudget(bool parsed, int seconds)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        Contract.Ensures((!parsed || seconds < 0) ? Contract.Result<int>() == 300000 : Contract.Result<int>() ==
            Math.Min((long)seconds * 1000, int.MaxValue));
        return SolverTimeout.Milliseconds(QueryRules.Timeout(parsed, seconds));
    }

    public static int ReplaySeconds(bool parsed, int seconds)
    {
        Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= 60);
        Contract.Ensures((Contract.Result<int>() == 0) == (parsed && seconds == 0));
        Contract.Ensures(Contract.Result<int>() == (parsed && seconds >= 0 && seconds < 60 ? seconds : 60));
        return SolverTimeout.FirstPass(QueryRules.Timeout(parsed, seconds), 60, true);
    }

    // Zero here means no retry. Never pass it to the solver as a finite timeout.
    public static int RetryBudget(string answer, int total, int spent)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        Contract.Ensures((Contract.Result<int>() > 0) == (answer == "unknown" && spent >= 0 && total > spent));
        Contract.Ensures(Contract.Result<int>() == 0 || (long)Contract.Result<int>() + spent == total);
        if (spent < 0 || spent > total || !SolverProtocol.RetryIsolated(answer, total, spent)) return 0;
        return QueryRules.Remaining(total, spent);
    }

    public static int CoverageBudget(int budget, bool quantified, bool sampled)
    {
        Contract.Requires(budget >= 0);
        Contract.Ensures((Contract.Result<int>() == 0) == (budget == 0));
        Contract.Ensures(Contract.Result<int>() == (quantified ? Math.Min(budget, 1000) : sampled && budget > 250 ? budget
            - 150 : budget));
        if (sampled && !quantified && (budget == 0 || budget > 250)) return SolverProtocol.AfterTrial(budget);
        return SolverProtocol.ProbeBudget(budget, quantified);
    }

    public static int LocalSeconds(int seconds)
    {
        Contract.Requires(seconds >= 0);
        Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= 5 && Contract.Result<int>() <= seconds);
        Contract.Ensures((Contract.Result<int>() == 0) == (seconds == 0));
        Contract.Ensures(Contract.Result<int>() == 5 || Contract.Result<int>() == seconds);
        return SolverTimeout.FirstPass(seconds, 5, true);
    }

    // A local instance can disprove a counterexample, never establish one.
    public static bool KeepLocal(string answer)
    {
        Contract.Ensures(Contract.Result<bool>() == (answer == "unsat"));
        return SolverProtocol.Coverage(answer) == Reachability.Impossible;
    }

    public static bool Recheck(string answer, bool global, bool dependent)
    {
        Contract.Ensures(!Contract.Result<bool>() == (answer == "unsat" || answer == "sat" && !global && !dependent));
        return SolverProtocol.RetryUniversal(answer, global || dependent);
    }

    public static BatchResult Complete(int asked, int received, int matching, bool clean, bool error)
    {
        Contract.Ensures((Contract.Result<BatchResult>() == BatchResult.Reject) == (asked != received || asked < 0 ||
            matching < 0 || matching > received || !clean || error));
        Contract.Ensures((Contract.Result<BatchResult>() == BatchResult.Cache) == (clean && !error && asked > 0 && asked ==
            received && matching == asked));
        Contract.Ensures((Contract.Result<BatchResult>() == BatchResult.Accept) == (clean && !error && asked == received &&
            matching >= 0 && matching <= received && (asked == 0 || matching != asked)));
        if (asked < 0 || received < 0 || (uint)matching > (uint)received) return BatchResult.Reject;
        return SolverProtocol.Batch(asked, received, matching, clean, error);
    }

    public static bool Match(string expected, SolverAnswer actual)
    {
        Contract.Ensures(Contract.Result<bool>() == (expected == "sat" && actual == SolverAnswer.Sat || expected == "unsat"
            && actual == SolverAnswer.Unsat));
        return SolverRules.CacheMatch(SolverRules.ParseAnswer(expected), actual);
    }

    public static int ModelStep(int depth, char c, int index, int length)
    {
        Contract.Ensures((Contract.Result<int>() == -1) == (index < 0 || index >= length || depth < 0 || depth ==
            int.MaxValue || depth == 0 && c != '(' || depth == 1 && c == ')' && index != length - 1));
        Contract.Ensures(Contract.Result<int>() == -1 || (long)Contract.Result<int>() == (long)depth + (c == '(' ? 1 : c ==
            ')' ? -1 : 0));
        if (index < 0 || index >= length || depth < 0 || depth == int.MaxValue) return -1;
        return SolverRules.ModelDepth(depth, c, index + 1 == length);
    }

    // The two header digests alone contain no answers.
    public static bool ReadCache(long length, int limit)
    {
        Contract.Ensures(Contract.Result<bool>() == (limit > 0 && length >= 194 && length % 65 == 64 && length < 65L *
            (limit + 2L)));
        return limit > 0 && length > 129 && SolverRules.CacheSize(length, limit);
    }

    // A hit in the previous run can be promoted into this run's live set.
    public static int Reuse(bool previous, bool current, int count, int capacity)
    {
        Contract.Ensures((Contract.Result<int>() == 0) == (!previous && !current));
        Contract.Ensures((Contract.Result<int>() == 2) == (previous && !current && count < capacity));
        Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= 2);
        if (current) return 1;
        if (!previous) return 0;
        return count < capacity ? 2 : 1;
    }

    public static bool TryMemory(string expected, bool disk)
    {
        Contract.Ensures(Contract.Result<bool>() == (!disk && expected == "unsat"));
        return !disk && Match(expected, SolverAnswer.Unsat);
    }
}
