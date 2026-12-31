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
