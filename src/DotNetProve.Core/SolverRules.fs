// Preserve the CLI's enum encodings, including unnamed values passed from C#.
namespace global

type SolverAnswer = Invalid = 0 | Sat = 1 | Unsat = 2 | Unknown = 3
type BatchResult = Reject = 0 | Accept = 1 | Cache = 2
type Reachability = Impossible = 0 | Unknown = 1 | Possible = 2

namespace DotNetProve.Core

open System.Diagnostics.Contracts
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

module SolverRules =
    // Reserve one eighth of the available memory across all workers.
    [<Pure>]
    let DefaultMemoryMb (availableBytes: int64) (jobs: int) =
        Contract.Requires(availableBytes >= 0L && jobs > 0)
        Contract.Ensures(Contract.Result<int>() >= 64 && Contract.Result<int>() <= 1024)
        Contract.Ensures(int64 (Contract.Result<int>()) =
            System.Math.Max(64L, System.Math.Min(1024L, availableBytes / 8388608L / int64 jobs)))
        let share = availableBytes / (8L * 1024L * 1024L) / int64 jobs
        if share < 64L then 64 elif share > 1024L then 1024 else int share

    [<Pure; NoCompilerInlining>]
    let ParseAnswer (text: string) =
        Contract.Requires(not (isNull text))
        Contract.Ensures((Contract.Result<SolverAnswer>() = SolverAnswer.Sat) = (text = "sat"))
        Contract.Ensures((Contract.Result<SolverAnswer>() = SolverAnswer.Unsat) = (text = "unsat"))
        Contract.Ensures((Contract.Result<SolverAnswer>() = SolverAnswer.Unknown) = (text = "unknown"))
        Contract.Ensures(uint32 (Contract.Result<SolverAnswer>()) <= 3u)
        match text with
        | "sat" -> SolverAnswer.Sat
        | "unsat" -> SolverAnswer.Unsat
        | "unknown" -> SolverAnswer.Unknown
        | _ -> SolverAnswer.Invalid

    // File mode Z3 may exit with 1 for get-value following unsat.
    [<Pure>]
    let CleanExit code stderr missingModel =
        Contract.Ensures(not (Contract.Result<bool>()) || (not stderr && (code = 0 || (code = 1 && missingModel))))
        Contract.Ensures(stderr || (code <> 0 && (code <> 1 || not missingModel)) || Contract.Result<bool>())
        match code with
        | 0 -> not stderr
        | 1 -> not stderr && missingModel
        | _ -> false

    [<Pure; NoCompilerInlining>]
    let MayLackModel answer =
        Contract.Ensures(Contract.Result<bool>() = (answer = SolverAnswer.Unsat || answer = SolverAnswer.Unknown))
        match answer with
        | SolverAnswer.Unsat | SolverAnswer.Unknown -> true
        | _ -> false

    // Only a nonempty unanimous batch can represent all its answers in the cache.
    [<Pure; NoCompilerInlining>]
    let FinishBatch asked received matching clean =
        Contract.Requires(asked >= 0 && received >= 0 && matching >= 0 && matching <= received)
        Contract.Ensures((Contract.Result<BatchResult>() = BatchResult.Reject) = (not clean || asked <> received))
        Contract.Ensures((Contract.Result<BatchResult>() = BatchResult.Cache) =
            (clean && asked > 0 && asked = received && matching = asked))
        Contract.Ensures(uint32 (Contract.Result<BatchResult>()) <= 2u)
        if not clean || received <> asked then BatchResult.Reject
        elif matching > 0 && matching = received then BatchResult.Cache
        else BatchResult.Accept

    [<Pure; NoCompilerInlining>]
    let CacheMatch expected actual =
        Contract.Ensures(Contract.Result<bool>() =
            ((expected = SolverAnswer.Sat && actual = SolverAnswer.Sat) ||
             (expected = SolverAnswer.Unsat && actual = SolverAnswer.Unsat)))
        match actual with
        | SolverAnswer.Sat | SolverAnswer.Unsat -> expected = actual
        | _ -> false

    [<Pure; NoCompilerInlining>]
    let RetryQuantified answer reachesQuantifier =
        Contract.Ensures(not (Contract.Result<bool>()) =
            (answer = SolverAnswer.Unsat || (answer = SolverAnswer.Sat && not reachesQuantifier)))
        match answer with
        | SolverAnswer.Unsat -> false
        | SolverAnswer.Sat -> reachesQuantifier
        | _ -> true

    [<Pure; NoCompilerInlining>]
    let Witness answer =
        Contract.Ensures((Contract.Result<Reachability>() = Reachability.Possible) = (answer = SolverAnswer.Sat))
        Contract.Ensures((Contract.Result<Reachability>() = Reachability.Impossible) = (answer = SolverAnswer.Unsat))
        Contract.Ensures(uint32 (Contract.Result<Reachability>()) <= 2u)
        match answer with
        | SolverAnswer.Sat -> Reachability.Possible
        | SolverAnswer.Unsat -> Reachability.Impossible
        | _ -> Reachability.Unknown

    // Consume a candidate model on unknown to preserve framing. Never publish it.
    [<Pure; NoCompilerInlining>]
    let ModelAllowed requested answer =
        Contract.Ensures(not (Contract.Result<bool>()) =
            (not requested || (answer <> SolverAnswer.Sat && answer <> SolverAnswer.Unknown)))
        match answer with
        | SolverAnswer.Sat | SolverAnswer.Unknown -> requested
        | _ -> false

    [<Pure; NoCompilerInlining>]
    let ModelDepth depth c last =
        Contract.Requires(depth >= 0 && depth < System.Int32.MaxValue)
        Contract.Ensures((Contract.Result<int>() = -1) =
            ((depth = 0 && c <> '(') || (depth = 1 && c = ')' && not last)))
        Contract.Ensures(Contract.Result<int>() = -1 ||
            Contract.Result<int>() - depth = (if c = '(' then 1 elif c = ')' then -1 else 0))
        match c with
        | '(' -> depth + 1
        | _ when depth = 0 -> -1
        | ')' when depth = 1 && not last -> -1
        | ')' -> depth - 1
        | _ -> depth

    [<Pure; NoCompilerInlining>]
    let CacheSize (length: int64) (maxEntries: int) =
        Contract.Requires(maxEntries >= 0)
        Contract.Ensures(Contract.Result<bool>() =
            (length >= 129L && length < (2L + int64 maxEntries) * 65L && length % 65L = 64L))
        length >= 129L && length <= 129L + 65L * int64 maxEntries && length % 65L = 64L

    [<Pure; NoCompilerInlining>]
    let RetryUnknown answer total spent =
        Contract.Requires(total >= 0 && spent >= 0 && spent <= total)
        Contract.Ensures(Contract.Result<bool>() = (answer = SolverAnswer.Unknown && total - spent > 0))
        answer = SolverAnswer.Unknown && spent < total

    [<Pure>]
    let LocalInstances enabled stringStore sums arrays folds =
        Contract.Ensures(not (Contract.Result<bool>()) =
            (not enabled || stringStore || sums <> 0 || arrays <> 0 || folds <> 0))
        enabled && not stringStore && sums = 0 && arrays = 0 && folds = 0

    // Zero means unlimited. A finite timeout must stay positive.
    [<Pure; NoCompilerInlining>]
    let FirstPass budget cap reserve =
        Contract.Requires(budget >= 0 && cap > 0)
        Contract.Ensures((Contract.Result<int>() = 0) = (budget = 0))
        Contract.Ensures(Contract.Result<int>() = (if reserve && cap < budget then cap else budget))
        if reserve then System.Math.Min(budget, cap) else budget
