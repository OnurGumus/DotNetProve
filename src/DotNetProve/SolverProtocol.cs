using System.Diagnostics.Contracts;

// Only accept complete responses. Parsing, caching and retrying have different evidence requirements.
[Pure]
static class SolverProtocol
{
    public const int TrialMilliseconds = 150;

    public static bool ProtocolError(bool unsupported, bool error, bool missingModel)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(!unsupported && (!error || missingModel))));
        return unsupported || error && !missingModel;
    }

    public static bool MissingModelAllowed(bool requested, bool more, SolverAnswer answer)
    {
        Contract.Ensures(Contract.Result<bool>() == (more && requested && (answer == SolverAnswer.Unknown || answer == SolverAnswer.Unsat)));
        return requested && more && SolverRules.MayLackModel(answer);
    }

    public static bool ReadModel(bool requested, SolverAnswer answer, bool more)
    {
        Contract.Ensures(Contract.Result<bool>() == (requested && more && (answer == SolverAnswer.Sat || answer == SolverAnswer.Unknown)));
        return more && SolverRules.ModelAllowed(requested, answer);
    }

    // Never consume a second answer as part of a multiline model.
    public static bool ModelLine(string line, bool error)
    {
        Contract.Requires(line != null);
        Contract.Ensures(Contract.Result<bool>() == (!error && line != "sat" && line != "unsat" && line != "unknown"));
        return !error && SolverRules.ParseAnswer(line!) == SolverAnswer.Invalid;
    }

    public static bool MissingWitness(bool requested, SolverAnswer answer, int modelLength)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(modelLength != 0 || !requested || answer != SolverAnswer.Sat)));
        return requested && answer == SolverAnswer.Sat && modelLength == 0;
    }

    public static BatchResult Batch(int asked, int received, int matching, bool clean, bool error)
    {
        Contract.Requires(asked >= 0 && received >= 0);
        Contract.Requires(matching >= 0 && matching <= received);
        Contract.Ensures((Contract.Result<BatchResult>() == BatchResult.Reject) == (error || !clean || received != asked));
        Contract.Ensures((Contract.Result<BatchResult>() == BatchResult.Cache) == (!error && clean && received == asked && asked > 0 && matching == asked));
        Contract.Ensures((Contract.Result<BatchResult>() == BatchResult.Accept) == (!error && clean && received == asked && (asked == 0 || matching != asked)));
        return SolverRules.FinishBatch(asked, received, matching, clean && !error);
    }

    public static bool InMemory(bool keep, bool interactive)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(keep || !interactive)));
        return !keep && interactive;
    }

    public static bool CanRemember(bool key, bool interactive, int entries)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(entries >= 4096 || !interactive || !key)));
        return key && interactive && entries < 4096;
    }

    public static bool CanPersist(bool configured, bool absolute, bool keep)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(keep || !configured || !absolute)));
        return configured && absolute && !keep;
    }

    // A witness under a weaker approximation needs the original quantified question.
    public static bool RetryUniversal(string answer, bool reaches)
    {
        Contract.Requires(answer != null);
        Contract.Ensures(Contract.Result<bool>() == (answer != "unsat" && (answer != "sat" || reaches)));
        return SolverRules.RetryQuantified(SolverRules.ParseAnswer(answer!), reaches);
    }

    public static bool RetryIsolated(string answer, int budget, int first)
    {
        Contract.Requires(answer != null);
        Contract.Requires(first >= 0 && first <= budget);
        Contract.Ensures(Contract.Result<bool>() == (answer == "unknown" && (long)budget - first > 0));
        return SolverRules.RetryUnknown(SolverRules.ParseAnswer(answer!), budget, first);
    }

    public static Reachability Coverage(string answer)
    {
        Contract.Requires(answer != null);
        Contract.Ensures((Contract.Result<Reachability>() == Reachability.Possible) == (answer == "sat"));
        Contract.Ensures((Contract.Result<Reachability>() == Reachability.Impossible) == (answer == "unsat"));
        Contract.Ensures((Contract.Result<Reachability>() == Reachability.Unknown) == (answer != "sat" && answer != "unsat"));
        return SolverRules.Witness(SolverRules.ParseAnswer(answer!));
    }

    public static int ProbeBudget(int budget, bool quantified)
    {
        Contract.Requires(budget >= 0);
        Contract.Ensures((Contract.Result<int>() == 0) == (budget == 0));
        Contract.Ensures(Contract.Result<int>() == (quantified && budget > 1000 ? 1000 : budget));
        return SolverTimeout.FirstPass(budget, 1000, quantified);
    }

    public static bool TryDecimalWitness(bool quantified, int loads, int budget)
    {
        Contract.Requires(budget >= 0);
        Contract.Ensures(Contract.Result<bool>() == (!(quantified || loads <= 0 || budget >= 1 && budget <= 250)));
        return !quantified && loads > 0 && (budget == 0 || budget > 250);
    }

    // Preserve the unlimited sentinel. A finite trial always leaves time for the full domain.
    public static int AfterTrial(int budget)
    {
        Contract.Requires(budget == 0 || budget > 250);
        Contract.Ensures((Contract.Result<int>() == 0) == (budget == 0));
        Contract.Ensures(budget == 0 || (Contract.Result<int>() > 100 && Contract.Result<int>() + 150L == budget));
        return budget == 0 ? 0 : budget - TrialMilliseconds;
    }

    public static int QuantifiedSeconds(int seconds, int attempts)
    {
        Contract.Requires(seconds >= 0);
        Contract.Ensures((Contract.Result<int>() == 0) == (seconds == 0));
        Contract.Ensures((long)seconds - Contract.Result<int>() == (attempts >= 2 && seconds > 5 ? seconds - 5 : 0));
        return SolverTimeout.FirstPass(seconds, 5, attempts > 1);
    }
}
