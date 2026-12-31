namespace global

// Keep every bit carried by an inline call, including unnamed flags.
[<System.Flags>]
type BodyChecks =
    | None = 0
    | NoAlloc = 1
    | NoOverflow = 2
    | Preconditions = 4
    | NoThrow = 8
    | TypedThrows = 16

type ObligationAction = Discard = 0 | Doubt = 1 | Record = 2

namespace DotNetProve.Core

open System.Diagnostics.Contracts
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

module ProofRules =
    // The IL constant is an unsigned bit pattern. Reject a negative Int32
    // before narrowing the path, even after a valid bound.
    [<Pure>]
    let MergeBound previous (candidate: uint64) =
        Contract.Requires(previous >= 0)
        Contract.Ensures((Contract.Result<int>() = -1) = (candidate > 2147483647UL))
        Contract.Ensures(candidate > 2147483647UL ||
            (Contract.Result<int>() >= 0 && Contract.Result<int>() <= previous &&
             uint64 (Contract.Result<int>()) <= candidate &&
             (Contract.Result<int>() = previous || uint64 (Contract.Result<int>()) = candidate)))
        if candidate > uint64 System.Int32.MaxValue then -1
        else System.Math.Min(previous, int candidate)

    [<Pure>]
    let ChecksAt inherited (pc: int) endPc =
        Contract.Ensures((Contract.Result<BodyChecks>() &&& ~~~BodyChecks.Preconditions) =
            (inherited &&& ~~~BodyChecks.Preconditions))
        Contract.Ensures(((Contract.Result<BodyChecks>() &&& BodyChecks.Preconditions) <> BodyChecks.None) =
            ((inherited &&& BodyChecks.Preconditions) <> BodyChecks.None || (inherited <> BodyChecks.None && pc < endPc)))
        if inherited <> BodyChecks.None && pc < endPc then inherited ||| BodyChecks.Preconditions
        else inherited

    [<Pure>]
    let Obligation knownTrue unreachable quiet =
        Contract.Ensures((Contract.Result<ObligationAction>() = ObligationAction.Discard) = (knownTrue || unreachable))
        Contract.Ensures((Contract.Result<ObligationAction>() = ObligationAction.Doubt) =
            (not knownTrue && not unreachable && quiet > 0))
        Contract.Ensures((Contract.Result<ObligationAction>() = ObligationAction.Record) =
            (not knownTrue && not unreachable && quiet <= 0))
        match knownTrue, unreachable with
        | true, _ | _, true -> ObligationAction.Discard
        | _ when quiet > 0 -> ObligationAction.Doubt
        | _ -> ObligationAction.Record

    [<Pure>]
    let BlocksCaller (callerWidth: int) calleeWidth (result: string) contract boundary =
        Contract.Requires(not (isNull result))
        Contract.Ensures(not (Contract.Result<bool>()) =
            (callerWidth <> calleeWidth || result = "proved" || not (contract || boundary)))
        callerWidth = calleeWidth && (contract || boundary) && result <> "proved"

    // A counterexample can coexist with an unanswered obligation. In that
    // case it supports neither inference nor an expected failure.
    type private FailureEvidence = Refutation | DependencyFailure | Inconclusive

    let private evidence refuted dependency unknown =
        if unknown then Inconclusive
        elif refuted then Refutation
        elif dependency then DependencyFailure
        else Inconclusive

    [<Pure>]
    let CanInfer requested (result: string) refuted unknown =
        Contract.Requires(not (isNull result))
        Contract.Ensures(not (Contract.Result<bool>()) =
            (not requested || (result <> "proved" && (not refuted || unknown))))
        if not requested then false
        elif result = "proved" then true
        else
            match evidence refuted false unknown with
            | Refutation -> true
            | DependencyFailure | Inconclusive -> false

    [<Pure>]
    let ExpectedFailure refuted reason dependency unknown =
        Contract.Ensures(not (Contract.Result<bool>()) =
            (unknown || (not refuted && (not reason || not dependency))))
        match evidence refuted dependency unknown with
        | Refutation -> true
        | DependencyFailure -> reason
        | Inconclusive -> false

    [<Pure>]
    let Matched ran suggest discovered filtered =
        Contract.Requires(ran >= 0 && discovered >= 0)
        Contract.Ensures(not (Contract.Result<bool>()) =
            (ran = 0 && (not suggest || (filtered && discovered = 0))))
        ran <> 0 || (suggest && (discovered > 0 || not filtered))

    // Abstract values can satisfy two contracts without establishing a
    // disagreement between concrete calls.
    [<Pure>]
    let AbstractComparison comparison contracts loopValues loopMemory =
        Contract.Requires(contracts >= 0 && loopValues >= 0 && loopMemory >= 0)
        Contract.Ensures(not (Contract.Result<bool>()) =
            (not comparison || (contracts = 0 && loopValues = 0 && loopMemory = 0)))
        comparison && (contracts > 0 || loopValues > 0 || loopMemory > 0)

    [<Pure>]
    let ConcreteMachine statics contracts bounded quantifiers loopValues loopMemory =
        Contract.Ensures(not (Contract.Result<bool>()) =
            (statics <> 0 || contracts <> 0 || bounded || quantifiers <> 0 || loopValues <> 0 || loopMemory <> 0))
        not bounded && (statics ||| contracts ||| quantifiers ||| loopValues ||| loopMemory) = 0

    [<Pure>]
    let LoopContext stack quiet constructing indices initializer =
        Contract.Requires(stack >= 0 && constructing >= 0 && indices >= 0)
        Contract.Ensures(not (Contract.Result<bool>()) =
            (stack <> 0 || quiet <> 0 || constructing > 0 || indices > 0 || initializer))
        stack = 0 && quiet = 0 && constructing = 0 && indices = 0 && not initializer

    [<Pure>]
    let Redundant reject accept =
        Contract.Ensures(not (Contract.Result<bool>()) =
            (reject <> Reachability.Impossible || accept <> Reachability.Possible))
        match reject, accept with
        | Reachability.Impossible, Reachability.Possible -> true
        | _ -> false

    [<Pure>]
    let ErrorDiagnostic (code: string) =
        Contract.Requires(not (isNull code))
        Contract.Ensures(Contract.Result<bool>() =
            (code = "PROVE004" || code = "PROVE007" || code = "PROVE008" || code = "PROVE009"))
        match code with
        | "PROVE004" | "PROVE007" | "PROVE008" | "PROVE009" -> true
        | _ -> false

    [<Pure>]
    let WorkerCount jobs pending replay =
        Contract.Requires(jobs > 0 && pending > 0)
        Contract.Ensures(Contract.Result<int>() > 0 && Contract.Result<int>() <= pending && Contract.Result<int>() <= jobs)
        Contract.Ensures(if replay then Contract.Result<int>() = 1
                         else Contract.Result<int>() = jobs || Contract.Result<int>() = pending)
        if replay then 1 else System.Math.Min(jobs, pending)
