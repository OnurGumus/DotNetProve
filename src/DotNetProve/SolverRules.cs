using System.Diagnostics.Contracts;

// Unknown is a complete protocol response, but never a proof or a witness.
enum SolverAnswer { Invalid, Sat, Unsat, Unknown }
enum BatchResult { Reject, Accept, Cache }

[Pure]
static class SolverRules
{
    // Share one eighth of the available memory across the requested jobs.
    // Even on a small host, leave enough room for Z3 to start.
    public static int DefaultMemoryMb(long availableBytes, int jobs)
    {
        Contract.Requires(availableBytes >= 0 && jobs > 0);
        Contract.Ensures(Contract.Result<int>() >= 64 && Contract.Result<int>() <= 1024);
        Contract.Ensures(Contract.Result<int>() ==
            System.Math.Max(64L, System.Math.Min(1024L, availableBytes / (8L * 1024 * 1024) / jobs)));

        long share = availableBytes / (8L * 1024 * 1024) / jobs;
        return share < 64 ? 64 : share > 1024 ? 1024 : (int)share;
    }

    public static SolverAnswer ParseAnswer(string text)
    {
        Contract.Requires(text != null);
        Contract.Ensures((Contract.Result<SolverAnswer>() == SolverAnswer.Sat) == (text == "sat"));
        Contract.Ensures((Contract.Result<SolverAnswer>() == SolverAnswer.Unsat) == (text == "unsat"));
        Contract.Ensures((Contract.Result<SolverAnswer>() == SolverAnswer.Unknown) == (text == "unknown"));
        Contract.Ensures((uint)Contract.Result<SolverAnswer>() <= 3);

        return text switch
        {
            "sat" => SolverAnswer.Sat,
            "unsat" => SolverAnswer.Unsat,
            "unknown" => SolverAnswer.Unknown,
            _ => SolverAnswer.Invalid
        };
    }

    // File mode Z3 exits with 1 for get-value following unsat. The reader
    // checks each diagnostic and its position separately.
    public static bool CleanExit(int code, bool stderr, bool missingModel)
    {
        Contract.Ensures(!Contract.Result<bool>() || !stderr && (code == 0 || code == 1 && missingModel));
        Contract.Ensures(stderr || code != 0 && (code != 1 || !missingModel) || Contract.Result<bool>());

        return !stderr && (code == 0 || code == 1 && missingModel);
    }

    public static bool MayLackModel(SolverAnswer answer)
    {
        Contract.Ensures(Contract.Result<bool>() == (answer == SolverAnswer.Unsat || answer == SolverAnswer.Unknown));
        return answer is SolverAnswer.Unsat or SolverAnswer.Unknown;
    }

    // A cache entry stands for every answer in the batch. A mixture of
    // sat and unsat is useful only to the current caller.
    public static BatchResult FinishBatch(int asked, int received, int matching, bool clean)
    {
        Contract.Requires(asked >= 0 && received >= 0 && matching >= 0 && matching <= received);
        Contract.Ensures((Contract.Result<BatchResult>() == BatchResult.Reject) == (!clean || asked != received));
        Contract.Ensures((Contract.Result<BatchResult>() == BatchResult.Cache) ==
            (clean && asked > 0 && asked == received && matching == asked));
        Contract.Ensures((uint)Contract.Result<BatchResult>() <= 2);

        if (received != asked || !clean) return BatchResult.Reject;
        return matching != 0 && matching == received ? BatchResult.Cache : BatchResult.Accept;
    }

    public static bool CacheMatch(SolverAnswer expected, SolverAnswer actual)
    {
        Contract.Ensures(Contract.Result<bool>() ==
            (expected == SolverAnswer.Sat && actual == SolverAnswer.Sat ||
             expected == SolverAnswer.Unsat && actual == SolverAnswer.Unsat));
        return expected == actual && actual is SolverAnswer.Sat or SolverAnswer.Unsat;
    }

    public static bool RetryQuantified(SolverAnswer answer, bool reachesQuantifier)
    {
        Contract.Ensures(!Contract.Result<bool>() ==
            (answer == SolverAnswer.Unsat || answer == SolverAnswer.Sat && !reachesQuantifier));
        return answer != SolverAnswer.Unsat && (answer != SolverAnswer.Sat || reachesQuantifier);
    }

    public static Reachability Witness(SolverAnswer answer)
    {
        Contract.Ensures((Contract.Result<Reachability>() == Reachability.Possible) == (answer == SolverAnswer.Sat));
        Contract.Ensures((Contract.Result<Reachability>() == Reachability.Impossible) == (answer == SolverAnswer.Unsat));
        Contract.Ensures((uint)Contract.Result<Reachability>() <= 2);
        return answer switch
        {
            SolverAnswer.Sat => Reachability.Possible,
            SolverAnswer.Unsat => Reachability.Impossible,
            _ => Reachability.Unknown
        };
    }

    // A model is never part of a query that only requests satisfiability.
    // Z3 can supply a candidate model even for unknown. Never use it.
    public static bool ModelAllowed(bool requested, SolverAnswer answer)
    {
        Contract.Ensures(!Contract.Result<bool>() ==
            (!requested || answer != SolverAnswer.Sat && answer != SolverAnswer.Unknown));
        return requested && answer is SolverAnswer.Sat or SolverAnswer.Unknown;
    }

    // Once the outer list closes there must be no trailing term or answer.
    // SMT expressions in get-value here contain no quoted strings.
    public static int ModelDepth(int depth, char c, bool last)
    {
        Contract.Requires(depth >= 0 && depth < int.MaxValue);
        Contract.Ensures((Contract.Result<int>() == -1) ==
            (depth == 0 && c != '(' || depth == 1 && c == ')' && !last));
        Contract.Ensures(Contract.Result<int>() == -1 ||
            Contract.Result<int>() - depth == (c == '(' ? 1 : c == ')' ? -1 : 0));
        if (depth == 0 && c != '(') return -1;
        int next = depth + (c == '(' ? 1 : c == ')' ? -1 : 0);
        return next == 0 && !last ? -1 : next;
    }

    // Check the shape before reading a cache file. Each record is a
    // SHA-256 digest in hex with a separator between adjacent records.
    public static bool CacheSize(long length, int maxEntries)
    {
        Contract.Requires(maxEntries >= 0);
        Contract.Ensures(Contract.Result<bool>() ==
            (length >= 129 && length < (2L + maxEntries) * 65 && length % 65 == 64));
        if (length < 129 || length > 129 + 65L * maxEntries) return false;
        return (length - 129) % 65 == 0;
    }

    public static bool RetryUnknown(SolverAnswer answer, int total, int spent)
    {
        Contract.Requires(total >= 0 && spent >= 0 && spent <= total);
        Contract.Ensures(Contract.Result<bool>() == (answer == SolverAnswer.Unknown && total - spent > 0));
        return answer == SolverAnswer.Unknown && spent < total;
    }

    public static bool LocalInstances(bool enabled, bool stringStore, int sums, int arrays, int folds)
    {
        Contract.Ensures(!Contract.Result<bool>() == (!enabled || stringStore || sums != 0 || arrays != 0 || folds != 0));
        return enabled && !stringStore && sums == 0 && arrays == 0 && folds == 0;
    }
}
