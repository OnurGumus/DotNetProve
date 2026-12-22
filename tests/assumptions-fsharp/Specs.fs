module Scores

open System.Diagnostics.Contracts
open System.Runtime.CompilerServices
open Library

// NoInlining keeps the call visible in a Release build.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let trusted (score: int) =
    Contract.Assume((score >= 0))
    score

[<MethodImpl(MethodImplOptions.NoInlining)>]
let contradictory (score: int) =
    Prove.Assume(score > 0)
    Prove.Assume(score < 0)
    score

let clean (score: int) : int =
    Contract.Ensures(Contract.Result<int>() >= 0)
    Contract.Assume((score >= 0))
    score

[<Prove>]
let statedInput (score: int) =
    Prove.Assume(score >= 0)
    score >= 0

[<Prove>]
let statedThroughWrapper (score: int) =
    assumes (score >= 0)
    score >= 0

type Score = Raw of int | Scaled of int * int

[<Prove>]
let statedByCase score =
    match score with
    | Raw n -> Prove.Assume(n >= 0)
    | Scaled (n, scale) -> Prove.Assume(n >= 0 && scale > 0)
    match score with
    | Raw n | Scaled (n, _) -> n >= 0

[<Prove>]
let hiddenInput score = trusted score >= 0

[<Prove>]
let established score = score < 0 || trusted score >= 0

[<Prove>]
let contradiction score = contradictory score = 12345

[<Prove>]
let throughContract score = clean score >= 0

[<Prove; ProveFails("returns false")>]
let tooHigh score = trusted score >= 10

// Release copies these helpers into their callers. The copied Assume still
// belongs to the helper, so it cannot state a caller's inputs.
let small (score: int) =
    Contract.Assume((score >= 0))
    score

let inline forced (score: int) =
    Prove.Assume(score >= 0)
    score

// An Assume of another type does not say that this spec states its input.
type Validator =
    static member inline Assume(score: int) = score

[<Prove>]
let unsettledName score = small (Validator.Assume score) >= 0

[<Prove>]
let copiedSmall score = small score >= 0

[<Prove>]
let copiedInline score = forced score >= 0

[<Prove>]
let copiedFromLibrary score = Library.fromLibrary score >= 0

[<Prove>]
let copiedIntoLet score =
    let kept = small score
    kept >= 0

// The other spec's claim covers fewer scores than this one.
[<Prove>]
let copiedSpec score = statedInput score

[<Prove>]
let statedAndCopied (score: int) =
    Prove.Assume(score < 100)
    small score >= 0

[<Prove>]
let copiedInArgument (score: int) =
    Prove.Assume(small score < 100)
    score >= 0

// A comment, a string or a longer name is no Assume.
[<Prove>]
let copiedBesideText (score: int) = small score >= 0 (* Prove.Assume(score >= 0) *) && "Assume".Length > 0

[<Prove>]
let statedAndEstablished (score: int) =
    Prove.Assume(score > 10)
    small score > 10

[<Prove>]
let statedOverLines (score: int) =
    Prove.Assume(
        score >= 0 // a lower bound
        && score < 10)
    score >= 0

[<Prove>]
let statedByPipe (score: int) =
    score >= 0 |> Prove.Assume
    score >= 0
