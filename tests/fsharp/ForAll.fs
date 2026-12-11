// Contract.ForAll from F#: the lambda becomes a closure class (first@6),
// read the same way as C#'s.
module ForAll
open System.Diagnostics.Contracts

let first (a: int[]) =
    Contract.Requires(not (isNull a) && a.Length > 0)
    Contract.Requires(Contract.ForAll(0, a.Length, fun i -> a.[i] >= 0))
    Contract.Ensures(Contract.Result<int>() >= 0)
    a.[0]

// For every length, by induction (Prove.Decreases).
let rec allNonNeg (a: int[]) (from: int) : bool =
    Contract.Requires(not (isNull a) && from >= 0 && from <= a.Length)
    Prove.Decreases(int64 a.Length - int64 from)
    Contract.Ensures((Contract.Result<bool>() = Contract.ForAll(from, a.Length, fun i -> a.[i] >= 0)))
    // Not a tail call: fsc turns one into a loop back to the start, through
    // the contract block.
    if from = a.Length then true
    else allNonNeg a (from + 1) && a.[from] >= 0

[<ProveFails("breaks the Requires")>]
let firstOfAny (a: int[]) =
    Contract.Requires(not (isNull a) && a.Length > 0)
    first a >= 0
