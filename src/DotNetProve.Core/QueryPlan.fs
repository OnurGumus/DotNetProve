module DotNetProve.Core.QueryPlan

open System
open System.Diagnostics.Contracts
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

[<Pure>]
let MillisecondBudget parsed seconds =
    Contract.Ensures(Contract.Result<int>() >= 0)
    Contract.Ensures(
        if not parsed || seconds < 0 then Contract.Result<int>() = 300000
        else int64 (Contract.Result<int>()) = Math.Min(int64 seconds * 1000L, int64 Int32.MaxValue))
    QueryRules.Timeout parsed seconds |> SolverTimeout.Milliseconds

[<Pure>]
let ReplaySeconds parsed seconds =
    Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= 60)
    Contract.Ensures((Contract.Result<int>() = 0) = (parsed && seconds = 0))
    Contract.Ensures(Contract.Result<int>() = (if parsed && seconds >= 0 && seconds < 60 then seconds else 60))
    SolverRules.FirstPass (QueryRules.Timeout parsed seconds) 60 true

// Zero here means no retry. Never pass it to the solver as a finite timeout.
[<Pure>]
let RetryBudget (answer: string) total spent =
    Contract.Ensures(Contract.Result<int>() >= 0)
    Contract.Ensures((Contract.Result<int>() > 0) = (answer = "unknown" && spent >= 0 && total > spent))
    Contract.Ensures(Contract.Result<int>() = 0 || int64 (Contract.Result<int>()) + int64 spent = int64 total)
    if spent < 0 || spent > total || isNull answer then 0
    elif SolverProtocol.RetryIsolated answer total spent then QueryRules.Remaining total spent
    else 0

[<Pure>]
let CoverageBudget budget quantified sampled =
    Contract.Requires(budget >= 0)
    Contract.Ensures((Contract.Result<int>() = 0) = (budget = 0))
    Contract.Ensures(Contract.Result<int>() =
        (if quantified then Math.Min(budget, 1000) elif sampled && budget > 250 then budget - 150 else budget))
    match quantified, sampled with
    | false, true when budget = 0 || budget > 250 -> SolverProtocol.AfterTrial budget
    | _ -> SolverProtocol.ProbeBudget budget quantified

[<Pure>]
let LocalSeconds seconds =
    Contract.Requires(seconds >= 0)
    Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= 5 && Contract.Result<int>() <= seconds)
    Contract.Ensures((Contract.Result<int>() = 0) = (seconds = 0))
    Contract.Ensures(Contract.Result<int>() = 5 || Contract.Result<int>() = seconds)
    SolverRules.FirstPass seconds 5 true

// A local instance can disprove a counterexample, never establish one.
[<Pure>]
let KeepLocal (answer: string) =
    Contract.Ensures(Contract.Result<bool>() = (answer = "unsat"))
    not (isNull answer) && SolverProtocol.Coverage answer = Reachability.Impossible

[<Pure>]
let Recheck (answer: string) globalContext dependent =
    Contract.Ensures(not (Contract.Result<bool>()) =
        (answer = "unsat" || answer = "sat" && not globalContext && not dependent))
    isNull answer || SolverProtocol.RetryUniversal answer (globalContext || dependent)

[<Pure>]
let Complete asked received matching clean error =
    Contract.Ensures((Contract.Result<BatchResult>() = BatchResult.Reject) =
        (asked <> received || asked < 0 || matching < 0 || matching > received || not clean || error))
    Contract.Ensures((Contract.Result<BatchResult>() = BatchResult.Cache) =
        (clean && not error && asked > 0 && asked = received && matching = asked))
    Contract.Ensures((Contract.Result<BatchResult>() = BatchResult.Accept) =
        (clean && not error && asked = received && matching >= 0 && matching <= received &&
         (asked = 0 || matching <> asked)))
    if asked < 0 || received < 0 || uint32 matching > uint32 received then BatchResult.Reject
    else SolverProtocol.Batch asked received matching clean error

[<Pure; NoCompilerInlining>]
let Match (expected: string) actual =
    Contract.Ensures(Contract.Result<bool>() =
        (expected = "sat" && actual = SolverAnswer.Sat || expected = "unsat" && actual = SolverAnswer.Unsat))
    not (isNull expected) && SolverRules.CacheMatch (SolverRules.ParseAnswer expected) actual

[<Pure>]
let ModelStep depth c index length =
    Contract.Ensures((Contract.Result<int>() = -1) =
        (index < 0 || index >= length || depth < 0 || depth = Int32.MaxValue ||
         depth = 0 && c <> '(' || depth = 1 && c = ')' && index <> length - 1))
    Contract.Ensures(Contract.Result<int>() = -1 ||
        (match c with
         | '(' -> int64 (Contract.Result<int>()) = int64 depth + 1L
         | ')' -> int64 (Contract.Result<int>()) = int64 depth - 1L
         | _ -> Contract.Result<int>() = depth))
    if index < 0 || index >= length || depth < 0 || depth = Int32.MaxValue then -1
    else SolverRules.ModelDepth depth c (index + 1 = length)

// The two header digests alone contain no answers.
[<Pure>]
let ReadCache (length: int64) limit =
    Contract.Ensures(Contract.Result<bool>() =
        (limit > 0 && length >= 194L && length % 65L = 64L && length < 65L * (int64 limit + 2L)))
    limit > 0 && length > 129L && SolverRules.CacheSize length limit

// Only a previous hit absent from the current run needs promotion.
[<Pure>]
let Reuse previous current (count: int) capacity =
    Contract.Ensures((Contract.Result<int>() = 0) = (not previous && not current))
    Contract.Ensures((Contract.Result<int>() = 2) = (previous && not current && count < capacity))
    Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= 2)
    match previous, current with
    | false, false -> 0
    | true, false when count < capacity -> 2
    | _ -> 1

[<Pure>]
let TryMemory expected disk =
    Contract.Ensures(Contract.Result<bool>() = (not disk && expected = "unsat"))
    not disk && Match expected SolverAnswer.Unsat

// For two products of equal width, bound all four factors so neither
// product can wrap or set its sign bit. Zero disables the extra implication.
[<Pure>]
let ProductLimit leftWidth rightWidth =
    Contract.Ensures(Contract.Result<uint64>() =
        (if leftWidth = 32 && rightWidth = 32 then 32767UL
         elif leftWidth = 64 && rightWidth = 64 then 2147483647UL
         else 0UL))
    match leftWidth with
    | 32 | 64 when leftWidth = rightWidth -> (1UL <<< (leftWidth / 2 - 1)) - 1UL
    | _ -> 0UL
