using System.Diagnostics.Contracts;

// Evidence required for the report, dependency closure and expected failures.
[Pure]
static class ResultPolicy
{
    public static bool Infer(bool requested, bool trial, bool mustFail, bool target)
    {
        Contract.Ensures(!Contract.Result<bool>() == (!target || mustFail || !requested && !trial));
        return (requested || trial) && !mustFail && target;
    }

    public static bool Explain(bool trial, bool editor, bool json, bool mustFail, bool target)
    {
        Contract.Ensures(!Contract.Result<bool>() == (trial || !editor && !json || mustFail || !target));
        return !trial && !mustFail && target && (editor || json);
    }

    public static bool ChangedDependencies(string status, bool sameContracts, bool sameBoundaries)
    {
        Contract.Ensures(Contract.Result<bool>() == (status == "proved" && (!sameContracts || !sameBoundaries)));
        return status == "proved" && !(sameContracts && sameBoundaries);
    }

    // Bounded results cannot discharge a contract used by another method.
    public static bool VerifiedAt(int required, int actual, string status)
    {
        Contract.Ensures(!Contract.Result<bool>() == (required != actual || status != "proved"));
        return required == actual && status == "proved";
    }

    // An empty string is a substring of every diagnostic.
    public static bool ReasonMatches(int length, bool contains)
    {
        Contract.Ensures(!Contract.Result<bool>() == (length <= 0 || !contains));
        return length > 0 && contains;
    }

    public static bool Expected(bool refuted, bool dependency, bool unknown, bool reason, bool allMatch)
    {
        Contract.Ensures(Contract.Result<bool>() == (!unknown && (refuted || dependency && reason) && (!reason ||
            allMatch)));
        return ProofRules.ExpectedFailure(refuted, reason, dependency, unknown) && (!reason || allMatch);
    }

    public static bool EditorProof(int shims, bool ok, bool mustFail, string result)
    {
        Contract.Ensures(!Contract.Result<bool>() == (shims != 0 || !ok || mustFail || result != "proved"));
        return shims == 0 && ok && !mustFail && result == "proved";
    }

    // An expected refutation makes no claim that a proof could weaken.
    public static bool NeedsUnconditional(bool required, bool ok, bool conditional, bool mustFail)
    {
        Contract.Ensures(!Contract.Result<bool>() == (!required || !ok || !conditional || mustFail));
        return required && ok && conditional && !mustFail;
    }

    public static string Status(bool exact, bool conditional, bool bounded, bool skipped, bool dependency, bool unknown, bool refuted)
    {
        Contract.Ensures((Contract.Result<string>() == "proved") == (exact && !conditional));
        Contract.Ensures((Contract.Result<string>() == "conditional") == (exact && conditional));
        Contract.Ensures((Contract.Result<string>() == "bounded") == (!exact && bounded));
        Contract.Ensures((Contract.Result<string>() == "skipped") == (!exact && !bounded && skipped));
        Contract.Ensures((Contract.Result<string>() == "dependency_unproved") == (!exact && !bounded && !skipped &&
            dependency));
        Contract.Ensures((Contract.Result<string>() == "unknown") == (!exact && !bounded && !skipped && !dependency &&
            unknown));
        Contract.Ensures((Contract.Result<string>() == "refuted") == (!exact && !bounded && !skipped && !dependency &&
            !unknown && refuted));
        Contract.Ensures((Contract.Result<string>() == "error") == (!exact && !bounded && !skipped && !dependency &&
            !unknown && !refuted));
        if (exact) return conditional ? "conditional" : "proved";
        if (bounded) return "bounded";
        if (skipped) return "skipped";
        if (dependency) return "dependency_unproved";
        if (unknown) return "unknown";
        return refuted ? "refuted" : "error";
    }

    public static bool Missing(int ran, bool suggest, int discovered, bool filtered)
    {
        Contract.Ensures(Contract.Result<bool>() == (ran < 0 || discovered < 0 || ran == 0 && (!suggest || filtered &&
            discovered == 0)));
        return ran < 0 || discovered < 0 || !ProofRules.Matched(ran, suggest, discovered, filtered);
    }

    public static bool Success(bool matched, int failures)
    {
        Contract.Ensures(!Contract.Result<bool>() == (!matched || failures != 0));
        return matched && failures == 0;
    }

    public static int Bound(int previous, bool bounded, int next)
    {
        Contract.Ensures(Contract.Result<int>() == (next < 0 || bounded && previous < 0 ? -1 : !bounded || previous > next
            ? next : previous));
        Contract.Ensures(Contract.Result<int>() < 0 || Contract.Result<int>() <= next && (!bounded ||
            Contract.Result<int>() <= previous));
        if (bounded && previous < 0) return -1;
        return ProofRules.MergeBound(bounded ? previous : int.MaxValue, (uint)next);
    }

    public static bool UncertainComparison(bool comparison, int contracts, int values, int memory)
    {
        Contract.Ensures(Contract.Result<bool>() == (comparison && (contracts != 0 || values != 0 || memory != 0)));
        if (contracts < 0 || values < 0 || memory < 0) return comparison;
        return ProofRules.AbstractComparison(comparison, contracts, values, memory);
    }

    // An abstract witness alone can neither refute nor prove the claim.
    public static int Inconclusive(int problems, bool invariant, bool comparison)
    {
        Contract.Ensures((Contract.Result<int>() == 1) == (problems == 0 && invariant));
        Contract.Ensures((Contract.Result<int>() == 2) == (problems == 0 && !invariant && comparison));
        Contract.Ensures((Contract.Result<int>() == 0) == (problems != 0 || !invariant && !comparison));
        if (problems != 0) return 0;
        return invariant ? 1 : comparison ? 2 : 0;
    }
}
