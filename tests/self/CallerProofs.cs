#if SELF_PROOF
// Check properties needed by callers outside the self-proof assembly.
static class CallerProofs
{
    // A discovery run can succeed without checking an annotated method.
    // A filter still has to match, and discovery cannot excuse a failure.
    [Prove]
    public static bool RunOutcome(int ran, bool suggest, int discovered, bool filtered, int failures)
    {
        bool matched = !ResultPolicy.Missing(ran, suggest, discovered, filtered);
        bool success = ResultPolicy.Success(matched, failures);
        if (ran < 0 || discovered < 0) return !matched && !success;
        if (failures != 0) return !success;
        if (ran > 0) return success;
        if (!suggest) return !success;
        return success == (!filtered || discovered > 0);
    }

    // One alternative for one problem. The two Boolean summaries cover
    // the remaining alternatives for it and all other reported problems.
    [Prove]
    public static bool FailureExpectation(bool refuted, bool dependency, bool unknown, bool hasReason,
        int length, bool contains, bool anotherMatch, bool otherProblemsMatch)
    {
        Prove.Assume(length >= 0);
        bool matches = anotherMatch || ResultPolicy.ReasonMatches(length, contains);
        bool accepted = ResultPolicy.Expected(refuted, dependency, unknown, hasReason,
            hasReason && matches && otherProblemsMatch);
        if (unknown) return !accepted;
        if (!hasReason) return accepted == refuted;
        if (!otherProblemsMatch || !anotherMatch && (length == 0 || !contains)) return !accepted;
        return accepted == (refuted || dependency);
    }

    // Model the last potential mismatch in CheckObligations. The caller
    // checks only whether the list of recorded problems is empty.
    [Prove]
    public static bool ObligationOutcome(int problems, bool invariant, bool comparison,
        int contracts, int values, int memory)
    {
        Prove.Assume(problems >= 0 && contracts >= 0 && values >= 0 && memory >= 0);
        bool uncertain = ResultPolicy.UncertainComparison(comparison, contracts, values, memory);
        int count = problems == 0 && comparison && !uncertain ? 1 : problems;
        int action = ResultPolicy.Inconclusive(count, invariant, uncertain);
        bool skip = action == 1 || action == 2;
        if (problems > 0 || comparison && contracts == 0 && values == 0 && memory == 0)
            return !skip && count > 0;
        if (invariant) return action == 1 && count == 0;
        if (comparison) return action == 2 && count == 0;
        return !skip && count == 0;
    }

    // JSON reports what happened. The editor also checks whether the
    // method was expected to fail before displaying a successful proof.
    [Prove]
    public static bool ReportedOutcome(string result, int shims, bool ok, bool expectedFailure,
        bool bounded, bool skipped, bool dependency, bool unknown, bool refuted)
    {
        string status = ResultPolicy.Status(result == "proved", shims != 0, bounded, skipped,
            dependency, unknown, refuted);
        bool badge = ResultPolicy.EditorProof(shims, ok, expectedFailure, result);
        if (badge != (status == "proved" && ok && !expectedFailure)) return false;
        return status == "proved" || status == "conditional" || status == "bounded" ||
            status == "skipped" || status == "dependency_unproved" || status == "unknown" ||
            status == "refuted" || status == "error";
    }

    // The recursive pass and inference look for positive evidence. The
    // dependency pass propagates failures. Neither can use another width.
    [Prove]
    public static bool DependencyEvidence(int required, int actual, string result, bool contract, bool boundary)
    {
        bool verified = ResultPolicy.VerifiedAt(required, actual, result);
        bool blocked = ProofRules.BlocksCaller(required, actual, result, contract, boundary);
        if (actual != required) return !verified && !blocked;
        if (verified != (result == "proved")) return false;
        return blocked == ((contract || boundary) && !verified);
    }

    [Prove]
    public static bool KnownOperation(string signature)
    {
        var op = WorkerRules.AtomicOperation(signature);
        return op is "" or "Increment" or "Decrement" or "Add" or "Exchange" or "CompareExchange" or "And" or "Or";
    }

    [Prove]
    public static bool KnownWitnessPart(int index, int initial, int steps, bool edge)
    {
        Prove.Assume(initial >= 0 && initial <= steps);
        var part = MachineRules.WitnessKind(index, initial, steps, edge);
        return part is WitnessPart.Initial or WitnessPart.Transition or WitnessPart.Edge or WitnessPart.State;
    }

    [Prove]
    public static bool KnownReachability(string answer)
    {
        var kind = SolverProtocol.Coverage(answer);
        return kind is Reachability.Impossible or Reachability.Possible or Reachability.Unknown;
    }

    // Solve must reject a bad batch even if all the answers read so far
    // match. Complete but inconclusive results belong to this request only.
    [Prove]
    public static bool BatchDisposition(int asked, int received, int matching, bool clean, bool error)
    {
        var result = QueryPlan.Complete(asked, received, matching, clean, error);
        if (!clean || error || received != asked || matching < 0 || matching > received)
            return result == BatchResult.Reject;
        return result == (matching > 0 && matching == received ? BatchResult.Cache : BatchResult.Accept);
    }

    // Pick one answer from a nonempty batch. Count all other matches
    // separately so that a single disagreement can prevent reuse at any size.
    [Prove]
    public static bool CacheEvidence(string expected, string answer, int count, int otherMatches, bool disk)
    {
        Prove.Assume(count > 0 && otherMatches >= 0 && otherMatches < count);
        var actual = SolverRules.ParseAnswer(answer);
        bool match = SolverRules.CacheMatch(SolverRules.ParseAnswer(expected), actual);
        int matching = match ? otherMatches + 1 : otherMatches;
        var result = QueryPlan.Complete(count, count, matching, true, false);
        bool proof = expected == "unsat" && answer == "unsat";
        bool witness = expected == "sat" && answer == "sat";
        bool unanimous = otherMatches == count - 1;
        if ((result == BatchResult.Cache) != (unanimous && (proof || witness))) return false;
        // Solve only creates worker keys for proofs. Disk lookups take
        // precedence even if that worker has already seen the script.
        bool memoryKey = QueryPlan.Match(expected, SolverAnswer.Unsat);
        if ((memoryKey && result == BatchResult.Cache) != (unanimous && proof)) return false;
        return QueryPlan.TryMemory(expected, disk) == (!disk && expected == "unsat");
    }

    // TryReuse may answer from either set, even when the live set is
    // full. Only a previous hit with room left can grow the live set.
    [Prove]
    public static bool CacheLookup(bool previous, bool current, int count, int capacity)
    {
        Prove.Assume(count >= 0 && count <= capacity && (!current || count > 0));
        int action = QueryPlan.Reuse(previous, current, count, capacity);
        if ((action != 0) != (previous || current)) return false;
        bool promote = action == 2;
        int next = promote ? checked(count + 1) : count;
        if (next > capacity || promote != (previous && !current && count < capacity)) return false;

        // Repeating the same lookup cannot insert a second copy.
        int again = QueryPlan.Reuse(previous, current || promote, next, capacity);
        return (again != 0) == (previous || current) && again != 2;
    }

    // CheckObligations splits a batch in seconds. Ask sends milliseconds
    // to Z3, where a zero timeout would mean unlimited time.
    [Prove]
    public static bool ObligationRetry(string answer, int seconds, int questions)
    {
        Prove.Assume(seconds >= 0 && questions > 0);
        int first = SolverProtocol.QuantifiedSeconds(seconds, questions);
        int retry = first < seconds ? QueryPlan.RetryBudget(answer, seconds, first) : 0;
        bool expected = answer == "unknown" && questions > 1 && seconds > 5;
        if (retry == 0) return !expected;
        int timeout = SolverTimeout.Milliseconds(retry);
        long remaining = retry * 1000L;
        return expected && retry + 5L == seconds && timeout > 0
            && timeout == (remaining > int.MaxValue ? int.MaxValue : remaining);
    }

    // CheckCoverage already works in milliseconds. A decimal sample can
    // shorten an unquantified pass without making it eligible for a retry.
    [Prove]
    public static bool CoverageRetry(string answer, int budget, bool quantified, bool sampled)
    {
        Prove.Assume(budget >= 0);
        int first = QueryPlan.CoverageBudget(budget, quantified, sampled);
        int retry = quantified ? QueryPlan.RetryBudget(answer, budget, first) : 0;
        bool expected = quantified && answer == "unknown" && budget > 1000;
        return expected ? retry > 0 && retry + 1000L == budget : retry == 0;
    }

    // Pick an arbitrary iteration of StoreMem or Span.Fill. The SMT extract
    // has inclusive endpoints, so even the highest bit must be below width.
    [Prove]
    public static bool StoreByteFits(int valueBits, int bytes, int index)
    {
        Prove.Assume(valueBits >= 0 && bytes >= 0 && bytes <= int.MaxValue / 8);
        int width = NumericModel.StoreWidth(valueBits, bytes);
        if (index >= 0 && index < bytes)
        {
            int low = ByteRanges.ByteLow(index);
            int high = StorageLayout.ByteHigh(index);
            if (low != 8L * index || high != low + 7L || high >= width) return false;
        }
        // Preserve the whole source and extend only as far as the store needs.
        long required = 8L * bytes;
        return width == (required > valueBits ? required : valueBits);
    }
}

sealed partial class World
{
    // SplitArgs advances past end. A leading comma must yield an empty part.
    [Prove]
    static bool ArgumentBoundary(string list, int start)
    {
        Prove.Assume(start >= 0 && start <= list.Length);
        int end = ArgumentEnd(list, start);
        if (start < list.Length && list[start] == ',') return end == start;
        return end == list.Length || list[end] == ',';
    }
}
#endif
