module Scores

open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

// Without NoInlining, a Release build can move the Assume into the spec,
// where it reads as the spec's own input restriction.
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
