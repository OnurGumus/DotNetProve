#if SELF_PROOF
static partial class CallerProofs
{
    // A pair can share a signed comparison only at a supported width.
    // Check the largest product the query allows, before any narrowing.
    [Prove]
    public static bool ProductCeiling(int left, int right)
    {
        ulong limit = QueryPlan.ProductLimit(left, right);
        if (left != right || left is not (32 or 64)) return limit == 0;
        ulong next = limit + 1;
        return next * next == (1UL << (left - 2)) &&
            limit * limit < (1UL << (left - 1));
    }

    // The local pass and the shared quantified pass reserve the same
    // five seconds at most. A shorter user timeout must win in both.
    [Prove]
    public static bool LocalBudget(int seconds)
    {
        Prove.Assume(seconds >= 0);
        int local = QueryPlan.LocalSeconds(seconds);
        return local == SolverProtocol.QuantifiedSeconds(seconds, 2);
    }

    // Replay is capped at one minute. The full search uses milliseconds
    // and must saturate before the signed 32-bit timeout would wrap.
    [Prove]
    public static bool SearchBudget(bool parsed, int seconds)
    {
        int replay = QueryPlan.ReplaySeconds(parsed, seconds);
        int search = QueryPlan.MillisecondBudget(parsed, seconds);
        if (!parsed || seconds < 0) return search == 300000 && replay == 60;
        if (seconds == 0) return search == 0 && replay == 0;
        if (replay <= 0 || replay * 1000L > search) return false;
        if (seconds <= 60) return replay == seconds && search == replay * 1000;
        return replay == 60 && search == (seconds > int.MaxValue / 1000 ? int.MaxValue : seconds * 1000);
    }

    // A decimal trial can establish reachability only within its sample.
    // On a miss, the unrestricted search still needs a positive budget.
    [Prove]
    public static bool DecimalTrial(int budget, bool quantified, int loads)
    {
        Prove.Assume(budget >= 0);
        int trial = QueryRules.TrialBudget(budget, quantified, loads);
        int full = QueryPlan.CoverageBudget(budget, quantified, trial != 0);
        if (quantified || loads <= 0) return trial == 0;
        if (budget == 0) return trial == 150 && full == 0;
        if (budget <= 250) return trial == 0 && full == budget;
        return trial == 150 && full > 100 && trial + (long)full == budget;
    }

    // A sample narrows the domain, while a local instance weakens the
    // question. The two passes therefore keep opposite kinds of evidence.
    [Prove]
    public static bool PartialEvidence(string answer, bool global, bool dependent, bool smaller)
    {
        bool witness = QueryRules.TrialWitness(answer);
        bool keep = QueryPlan.KeepLocal(answer);
        bool retry = QueryPlan.Recheck(answer, global, dependent);
        if (QueryRules.CanRefine(answer, smaller) != (witness && smaller)) return false;
        if (answer == "unsat") return keep && !witness && !retry;
        if (answer == "sat") return !keep && witness && retry == (global || dependent);
        return !keep && !witness && retry;
    }

    // A nonempty collection of any of the three index kinds disables
    // local instantiation, even if the other two collections are empty.
    [Prove]
    public static bool LocalEligibility(bool enabled, bool strings, int sums, int arrays, int folds)
    {
        Prove.Assume(sums >= 0 && arrays >= 0 && folds >= 0);
        bool local = SolverRules.LocalInstances(enabled, strings, sums, arrays, folds);
        if ((long)sums + arrays + folds > 0) return !local;
        return local == (enabled && !strings);
    }

    // The cache writer emits two header digests and one digest per key.
    // A partial final record or a header with no keys cannot supply a hit.
    [Prove]
    public static bool CacheRecords(long length, int limit)
    {
        bool read = QueryPlan.ReadCache(length, limit);
        if (length <= 129 || limit <= 0) return !read;
        if (length > 129L + 65L * limit) return !read;
        return read == (length % 65 == 64);
    }

    // Trace mode must execute the solver. A memory key comes from an
    // interactive worker, and reaching capacity must prevent insertion.
    [Prove]
    public static bool CacheModes(bool keep, bool interactive, bool configured, bool absolute, int count)
    {
        Prove.Assume(count >= 0);
        bool disk = SolverProtocol.CanPersist(configured, absolute, keep);
        bool key = SolverProtocol.InMemory(keep, interactive);
        bool insert = SolverProtocol.CanRemember(key, interactive, count);
        if (keep) return !disk && !key && !insert;
        if (disk != (configured && absolute) || key != interactive) return false;
        return insert == (interactive && count + 1L <= 4096);
    }

    // A requested sat witness needs a real model. Unknown may carry a
    // candidate model or a missing-model diagnostic, but proves nothing.
    [Prove]
    public static bool ModelRequest(bool requested, bool more, SolverAnswer answer, int length)
    {
        Prove.Assume(length >= 0);
        bool missing = SolverProtocol.MissingWitness(requested, answer, length);
        bool diagnostic = SolverProtocol.MissingModelAllowed(requested, more, answer);
        bool read = SolverProtocol.ReadModel(requested, answer, more);
        if (missing != (requested && answer == SolverAnswer.Sat && length == 0)) return false;
        if (!requested || !more) return !diagnostic && !read;
        if (answer == SolverAnswer.Unknown) return diagnostic && read;
        return diagnostic == (answer == SolverAnswer.Unsat) && read == (answer == SolverAnswer.Sat);
    }

    // A missing-model diagnostic is allowed only outside a model. An echo
    // or a second solver answer must not become part of the witness.
    [Prove]
    public static bool ModelContinuation(string line, bool error, bool missing, bool echo)
    {
        bool unsupported = line == "unsupported";
        bool outer = SolverProtocol.ProtocolError(unsupported, error, error && missing, false);
        if (outer != (unsupported || error && !missing)) return false;
        bool bad = SolverProtocol.ProtocolError(unsupported, error, error && missing, true);
        bool text = SolverProtocol.ModelLine(line, bad, echo);
        if (unsupported || error || echo) return !text;
        return text == (SolverRules.ParseAnswer(line) == SolverAnswer.Invalid);
    }

    // Even the largest available-memory report and the smallest per-worker
    // share must stay within the solver's supported process limits.
    [Prove]
    public static bool WorkerMemory(long availableBytes, int jobs)
    {
        Prove.Assume(availableBytes >= 0 && jobs > 0);
        int mb = SolverRules.DefaultMemoryMb(availableBytes, jobs);
        long share = availableBytes / (8L * 1024 * 1024) / jobs;
        return mb == (share < 64 ? 64 : share > 1024 ? 1024 : (int)share);
    }

    // The outer list can close only at the final character of its line.
    // Closing an inner list must leave the outer list open.
    [Prove]
    public static bool ModelBoundary(int depth, char c, int index, int length)
    {
        int next = QueryPlan.ModelStep(depth, c, index, length);
        if (index < 0 || index >= length || depth < 0 || depth == int.MaxValue) return next == -1;
        if (c == '(') return next == depth + 1;
        if (depth == 0) return next == -1;
        if (c != ')') return next == depth;
        if (depth > 1) return next == depth - 1;
        return next == (index + 1 == length ? 0 : -1);
    }

    // Even a complete, unanimous batch must be discarded on a dirty
    // exit. File-mode Z3 may exit with 1 after get-value on unsat.
    [Prove]
    public static bool SolverExit(int code, bool stderr, bool missing, bool error)
    {
        bool clean = SolverRules.CleanExit(code, stderr, missing);
        var batch = QueryPlan.Complete(1, 1, 1, clean, error);
        if (stderr || error) return batch == BatchResult.Reject;
        if (code == 0 || code == 1 && missing) return batch == BatchResult.Cache;
        return batch == BatchResult.Reject;
    }

    // PreferSmallInputs tries signed intervals around zero. The lower
    // endpoint must be encoded at the input width, including the sign bit.
    [Prove]
    public static bool SmallInterval(int bound, int bits)
    {
        Prove.Assume(bits >= 1 && bits <= 64 && bound >= 0 && (ulong)bound <= (1UL << (bits - 1)));
        ulong lower = QueryRules.NegativeBound(bound, bits);
        ulong mask = ConstantBits.Mask(bits);
        if (bound == 0) return lower == 0;
        if (lower != mask - (ulong)bound + 1) return false;
        return QueryRules.Magnitude(lower, bits) == (ulong)bound;
    }

    // Compare the F# witness arithmetic against the constant folder for
    // all words, including unused high bits and the minimum signed word.
    [Prove]
    public static bool WitnessWord(ulong word, int bound, int bits)
    {
        Prove.Assume(bits >= 1 && bits <= 64 && bound >= 0);
        long signed = ConstantBits.SignExtend(word, bits);
        ulong magnitude = signed >= 0 ? (ulong)signed : unchecked(0UL - (ulong)signed);
        return QueryRules.Magnitude(word, bits) == magnitude &&
            QueryRules.NegativeBound(bound, bits) == ConstantEvaluator.Normalize(unchecked((ulong)-bound), bits);
    }
}
#endif
