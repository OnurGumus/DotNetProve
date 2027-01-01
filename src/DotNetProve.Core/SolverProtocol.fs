module DotNetProve.Core.SolverProtocol

open System.Diagnostics.Contracts
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

[<Literal>]
let TrialMilliseconds = 150

// The only allowed diagnostic replaces an absent model. Once the opening
// list has been consumed, even this diagnostic interrupts the response.
[<Pure>]
let ProtocolError unsupported error missingModel insideModel =
    Contract.Ensures(not (Contract.Result<bool>()) =
        (not unsupported && (not error || (missingModel && not insideModel))))
    unsupported || (error && (insideModel || not missingModel))

[<Pure>]
let MissingModelAllowed requested more answer =
    Contract.Ensures(Contract.Result<bool>() =
        (more && requested && (answer = SolverAnswer.Unknown || answer = SolverAnswer.Unsat)))
    requested && more && SolverRules.MayLackModel answer

[<Pure>]
let ReadModel requested answer more =
    Contract.Ensures(Contract.Result<bool>() =
        (requested && more && (answer = SolverAnswer.Sat || answer = SolverAnswer.Unknown)))
    more && SolverRules.ModelAllowed requested answer

[<Pure>]
let ModelLine (line: string) error echo =
    Contract.Requires(not (isNull line))
    Contract.Ensures(Contract.Result<bool>() =
        (not error && not echo && line <> "sat" && line <> "unsat" && line <> "unknown"))
    not (error || echo) && SolverRules.ParseAnswer line = SolverAnswer.Invalid

[<Pure>]
let MissingWitness requested answer modelLength =
    Contract.Ensures(Contract.Result<bool>() = not (modelLength <> 0 || not requested || answer <> SolverAnswer.Sat))
    requested && answer = SolverAnswer.Sat && modelLength = 0

[<Pure; NoCompilerInlining>]
let Batch asked received matching clean error =
    Contract.Requires(asked >= 0 && received >= 0)
    Contract.Requires(matching >= 0 && matching <= received)
    Contract.Ensures((Contract.Result<BatchResult>() = BatchResult.Reject) = (error || not clean || received <> asked))
    Contract.Ensures((Contract.Result<BatchResult>() = BatchResult.Cache) =
        (not error && clean && received = asked && asked > 0 && matching = asked))
    Contract.Ensures((Contract.Result<BatchResult>() = BatchResult.Accept) =
        (not error && clean && received = asked && (asked = 0 || matching <> asked)))
    SolverRules.FinishBatch asked received matching (clean && not error)

[<Pure>]
let InMemory keep interactive =
    Contract.Ensures(Contract.Result<bool>() = not (keep || not interactive))
    not keep && interactive

[<Pure>]
let CanRemember key interactive entries =
    Contract.Ensures(Contract.Result<bool>() = not (entries >= 4096 || not interactive || not key))
    key && interactive && entries < 4096

[<Pure>]
let CanPersist configured absolute keep =
    Contract.Ensures(Contract.Result<bool>() = not (keep || not configured || not absolute))
    configured && absolute && not keep

[<Pure; NoCompilerInlining>]
let RetryUniversal (answer: string) reaches =
    Contract.Requires(not (isNull answer))
    Contract.Ensures(Contract.Result<bool>() = (answer <> "unsat" && (answer <> "sat" || reaches)))
    SolverRules.RetryQuantified (SolverRules.ParseAnswer answer) reaches

[<Pure; NoCompilerInlining>]
let RetryIsolated (answer: string) budget first =
    Contract.Requires(not (isNull answer))
    Contract.Requires(first >= 0 && first <= budget)
    Contract.Ensures(Contract.Result<bool>() = (answer = "unknown" && int64 budget - int64 first > 0L))
    SolverRules.RetryUnknown (SolverRules.ParseAnswer answer) budget first

[<Pure; NoCompilerInlining>]
let Coverage (answer: string) =
    Contract.Requires(not (isNull answer))
    Contract.Ensures((Contract.Result<Reachability>() = Reachability.Possible) = (answer = "sat"))
    Contract.Ensures((Contract.Result<Reachability>() = Reachability.Impossible) = (answer = "unsat"))
    Contract.Ensures((Contract.Result<Reachability>() = Reachability.Unknown) = (answer <> "sat" && answer <> "unsat"))
    SolverRules.Witness (SolverRules.ParseAnswer answer)

[<Pure; NoCompilerInlining>]
let ProbeBudget budget quantified =
    Contract.Requires(budget >= 0)
    Contract.Ensures((Contract.Result<int>() = 0) = (budget = 0))
    Contract.Ensures(Contract.Result<int>() = (if quantified && budget > 1000 then 1000 else budget))
    SolverRules.FirstPass budget 1000 quantified

[<Pure>]
let TryDecimalWitness quantified loads budget =
    Contract.Requires(budget >= 0)
    Contract.Ensures(Contract.Result<bool>() = not (quantified || loads <= 0 || (budget >= 1 && budget <= 250)))
    not quantified && loads > 0 && (budget = 0 || budget > 250)

[<Pure; NoCompilerInlining>]
let AfterTrial budget =
    Contract.Requires(budget = 0 || budget > 250)
    Contract.Ensures((Contract.Result<int>() = 0) = (budget = 0))
    Contract.Ensures(budget = 0 || (Contract.Result<int>() > 100 && int64 (Contract.Result<int>()) + 150L = int64 budget))
    if budget = 0 then 0 else budget - TrialMilliseconds

[<Pure>]
let QuantifiedSeconds seconds attempts =
    Contract.Requires(seconds >= 0)
    Contract.Ensures((Contract.Result<int>() = 0) = (seconds = 0))
    Contract.Ensures(int64 seconds - int64 (Contract.Result<int>()) =
        (if attempts >= 2 && seconds > 5 then int64 seconds - 5L else 0L))
    SolverRules.FirstPass seconds 5 (attempts > 1)
