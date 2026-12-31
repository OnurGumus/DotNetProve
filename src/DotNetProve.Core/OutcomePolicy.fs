module DotNetProve.Core.OutcomePolicy

open System.Diagnostics.Contracts

// Findings can overlap. In particular, a counterexample does not settle a
// second obligation whose solver response was unknown.
type private Outcome =
    | Proved
    | Conditional
    | Bounded
    | Skipped
    | DependencyUnproved
    | Unknown
    | Refuted
    | Error

let private classify exact conditional bounded skipped dependency unknown refuted =
    if exact then
        if conditional then Conditional else Proved
    elif bounded then Bounded
    elif skipped then Skipped
    elif dependency then DependencyUnproved
    elif unknown then Unknown
    elif refuted then Refuted
    else Error

[<Pure>]
let Status exact conditional bounded skipped dependency unknown refuted =
    Contract.Ensures((Contract.Result<string>() = "proved") = (exact && not conditional))
    Contract.Ensures((Contract.Result<string>() = "conditional") = (exact && conditional))
    Contract.Ensures((Contract.Result<string>() = "bounded") = (not exact && bounded))
    Contract.Ensures((Contract.Result<string>() = "skipped") = (not (exact || bounded) && skipped))
    Contract.Ensures((Contract.Result<string>() = "dependency_unproved") =
        (not (exact || bounded || skipped) && dependency))
    Contract.Ensures((Contract.Result<string>() = "unknown") =
        (not (exact || bounded || skipped || dependency) && unknown))
    Contract.Ensures((Contract.Result<string>() = "refuted") =
        (not (exact || bounded || skipped || dependency || unknown) && refuted))
    Contract.Ensures((Contract.Result<string>() = "error") =
        not (exact || bounded || skipped || dependency || unknown || refuted))
    match classify exact conditional bounded skipped dependency unknown refuted with
    | Proved -> "proved"
    | Conditional -> "conditional"
    | Bounded -> "bounded"
    | Skipped -> "skipped"
    | DependencyUnproved -> "dependency_unproved"
    | Unknown -> "unknown"
    | Refuted -> "refuted"
    | Error -> "error"

// Only the exact result discharges dependencies. Bounded successes also
// start with "proved", but say nothing about larger inputs.
[<Pure; NoCompilerInlining>]
let internal (|ExactProof|_|) (result: string) =
    Contract.Ensures(Contract.Result<bool>() = (result = "proved"))
    match result with
    | "proved" -> true
    | _ -> false

[<Pure>]
let ChangedDependencies status sameContracts sameBoundaries =
    Contract.Ensures(Contract.Result<bool>() = (status = "proved" && (not sameContracts || not sameBoundaries)))
    match status with
    | ExactProof -> not (sameContracts && sameBoundaries)
    | _ -> false

[<Pure>]
let VerifiedAt (required: int) actual status =
    Contract.Ensures(not (Contract.Result<bool>()) = (required <> actual || status <> "proved"))
    match status with
    | ExactProof -> required = actual
    | _ -> false

[<Pure>]
let EditorProof shims ok mustFail result =
    Contract.Ensures(not (Contract.Result<bool>()) = (shims <> 0 || not ok || mustFail || result <> "proved"))
    match result with
    | ExactProof -> shims = 0 && ok && not mustFail
    | _ -> false

// Approval can change the badge. Coverage still records the assumption
// for exact proofs, and keeps bounded evidence in its own category.
[<Pure>]
let ConditionalCoverage result conditional =
    Contract.Ensures(Contract.Result<bool>() = (result = "proved" && conditional))
    match result with
    | ExactProof -> conditional
    | _ -> false

[<Pure>]
let Infer requested trial mustFail target =
    Contract.Ensures(not (Contract.Result<bool>()) = (not target || mustFail || not (requested || trial)))
    (requested || trial) && not mustFail && target

[<Pure>]
let Explain trial editor json mustFail target =
    Contract.Ensures(not (Contract.Result<bool>()) = (trial || not (editor || json) || mustFail || not target))
    not trial && not mustFail && target && (editor || json)

// Empty alternatives match every diagnostic.
[<Pure>]
let ReasonMatches length contains =
    Contract.Ensures(not (Contract.Result<bool>()) = (length <= 0 || not contains))
    length > 0 && contains

[<Pure>]
let Expected refuted dependency unknown reason allMatch =
    Contract.Ensures(Contract.Result<bool>() =
        (not unknown && (refuted || (dependency && reason)) && (not reason || allMatch)))
    ProofRules.ExpectedFailure refuted reason dependency unknown && (not reason || allMatch)

// An expected refutation makes no claim that a proof could weaken.
[<Pure>]
let NeedsUnconditional required ok conditional mustFail =
    Contract.Ensures(not (Contract.Result<bool>()) = (not required || not ok || not conditional || mustFail))
    required && ok && conditional && not mustFail

[<Pure>]
let Missing ran suggest discovered filtered =
    Contract.Ensures(Contract.Result<bool>() =
        (ran < 0 || discovered < 0 || (ran = 0 && (not suggest || (filtered && discovered = 0)))))
    ran < 0 || discovered < 0 || not (ProofRules.Matched ran suggest discovered filtered)

[<Pure>]
let Success matched failures =
    Contract.Ensures(not (Contract.Result<bool>()) = (not matched || failures <> 0))
    matched && failures = 0

[<Pure>]
let Bound previous bounded next =
    Contract.Ensures(Contract.Result<int>() =
        (if next < 0 || (bounded && previous < 0) then -1
         elif not bounded || previous > next then next else previous))
    Contract.Ensures(Contract.Result<int>() < 0 ||
        (Contract.Result<int>() <= next && (not bounded || Contract.Result<int>() <= previous)))
    if bounded && previous < 0 then -1
    else ProofRules.MergeBound (if bounded then previous else System.Int32.MaxValue) (uint64 (uint32 next))

[<Pure>]
let UncertainComparison comparison contracts values memory =
    Contract.Ensures(Contract.Result<bool>() = (comparison && (contracts <> 0 || values <> 0 || memory <> 0)))
    if contracts < 0 || values < 0 || memory < 0 then comparison
    else ProofRules.AbstractComparison comparison contracts values memory

type Resolution = Continue = 0 | SkipInvariant = 1 | SkipComparison = 2

// A concrete problem takes priority over an abstract witness.
[<Pure>]
let Inconclusive problems invariant comparison =
    Contract.Ensures((Contract.Result<Resolution>() = Resolution.SkipInvariant) = (problems = 0 && invariant))
    Contract.Ensures((Contract.Result<Resolution>() = Resolution.SkipComparison) =
        (problems = 0 && not invariant && comparison))
    Contract.Ensures((Contract.Result<Resolution>() = Resolution.Continue) =
        (problems <> 0 || not (invariant || comparison)))
    match problems, invariant, comparison with
    | 0, true, _ -> Resolution.SkipInvariant
    | 0, false, true -> Resolution.SkipComparison
    | _ -> Resolution.Continue
