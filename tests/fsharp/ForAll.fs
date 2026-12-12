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

let setAt (a: int[]) (k: int) (value: int) =
    Contract.Requires(not (isNull a) && k >= 0 && k < a.Length)
    Contract.Ensures(Contract.ForAll(0, a.Length, fun i -> i = k || a.[i] = Contract.OldValue(a.[i])))
    Contract.Ensures(a.[k] = value)
    a.[k] <- value

[<ProveFails("breaks its Ensures")>]
let unchanged (a: int[]) =
    Contract.Requires(not (isNull a) && a.Length = 1)
    Contract.Ensures(Contract.Exists(0, a.Length, fun i -> a.[i] <> Contract.OldValue(a.[i])))
    ()

let swap (a: byte[]) (x: int) (y: int) =
    Contract.Requires(not (isNull a) && x >= 0 && x < a.Length && y >= 0 && y < a.Length)
    Prove.EnsuresPermutation(a)
    let tmp = a.[x]
    a.[x] <- a.[y]
    a.[y] <- tmp

[<ProveFails("breaks Prove.EnsuresPermutation")>]
let overwrite (a: byte[]) =
    Contract.Requires(not (isNull a) && a.Length = 1 && a.[0] = 0uy)
    Prove.EnsuresPermutation(a)
    a.[0] <- 1uy
