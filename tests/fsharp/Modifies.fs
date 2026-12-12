module ArrayFrames
open System.Diagnostics.Contracts

let clearSegment (a: int[]) (lo: int) (hi: int) =
    Contract.Requires(not (isNull (a : _ array | null)) && 0 <= lo && lo <= hi && hi <= a.Length)
    Prove.Modifies(a, lo, hi)
    Contract.Ensures(Contract.ForAll(lo, hi, fun k -> a.[k] = 0))
    for i = lo to hi - 1 do
        Prove.Invariant(lo <= i && i <= hi)
        Prove.Invariant(Contract.ForAll(lo, i, fun k -> a.[k] = 0))
        Prove.Decreases(int64 hi - int64 i)
        a.[i] <- 0

[<Prove>]
let outsideUnchanged (a: int[]) (lo: int) (hi: int) (k: int) =
    Prove.Assume(not (isNull (a : _ array | null)) && 0 <= lo && lo <= hi && hi <= a.Length)
    Prove.Assume(0 <= k && k < a.Length)
    let old = a.[k]
    clearSegment a lo hi
    a.[k] = (if lo <= k && k < hi then 0 else old)

[<Prove>]
let loopOnly (a: int[]) =
    Prove.Assume(not (isNull (a : _ array | null)) && a.Length > 0)
    let old = a.[0]
    for i = a.Length - 1 downto 1 do
        Prove.Invariant(1 <= i && i < a.Length)
        Prove.Modifies(a, 1, a.Length)
        Prove.Decreases(int64 i)
        a.[i] <- 0
    a.[0] = old

[<ProveFails("writes outside loop Prove.Modifies")>]
let wrongLoop (a: int[]) =
    Prove.Assume(not (isNull (a : _ array | null)) && a.Length = 2)
    let mutable i = 1
    while i < a.Length do
        Prove.Invariant(1 <= i && i <= a.Length)
        Prove.Modifies(a, 1, a.Length)
        Prove.Decreases(int64 a.Length - int64 i)
        a.[i - 1] <- 0
        i <- i + 1
    true

[<ProveFails("writes outside Prove.Modifies")>]
let writesPastEnd (a: byte[]) =
    Contract.Requires(not (isNull (a : _ array | null)) && a.Length = 2)
    Prove.Modifies(a, 0, 1)
    a.[1] <- 42uy

[<ProveFails("invalid Prove.Modifies range")>]
let negativeStart (a: byte[]) =
    Contract.Requires(not (isNull (a : _ array | null)) && a.Length = 1)
    Prove.Modifies(a, -1, 1)

[<ProveFails("writes outside loop Prove.Modifies")>]
let movingBounds (a: byte[]) =
    Prove.Assume(not (isNull (a : _ array | null)) && a.Length = 2)
    for i = 0 to 1 do
        Prove.Invariant(0 <= i && i <= 2)
        Prove.Modifies(a, i, i + 1)
        Prove.Decreases(1L - int64 i)
        a.[i] <- 0uy
    true

let setFirst (a: byte[]) =
    Contract.Requires(not (isNull (a : _ array | null)) && a.Length > 0)
    Prove.Modifies(a, 0, 1)
    a.[0] <- 1uy

[<ProveFails("returns false")>]
let alias (a: byte[]) (b: byte[]) =
    Prove.Assume(not (isNull (a : _ array | null)) && a.Length = 1 && not (isNull (b : _ array | null)) && b.Length = 1 && b.[0] = 0uy)
    setFirst a
    b.[0] = 0uy

[<Prove>]
let emptyCall (a: int[]) (i: int) =
    Prove.Assume(not (isNull (a : _ array | null)) && 0 <= i && i < a.Length)
    let old = a.[i]
    clearSegment a i i
    a.[i] = old

let methodLoop (a: byte[]) =
    Contract.Requires(not (isNull (a : _ array | null)) && a.Length > 0)
    Prove.Modifies(a, 1, a.Length)
    Contract.Ensures(a.[0] = Contract.OldValue(a.[0]))
    for i in 1 .. a.Length - 1 do
        Prove.Invariant(1 <= i && i <= a.Length)
        Prove.Decreases(int64 a.Length - int64 i)
        a.[i] <- 0uy

// The caller alone knows the two bounds are equal.
let writeIfNonempty (a: byte[]) (lo: int) (hi: int) =
    Contract.Requires(not (isNull (a : _ array | null)) && 0 <= lo && lo <= hi && hi <= a.Length)
    Prove.Modifies(a, lo, hi)
    Prove.Modifies(a, a.Length, a.Length)
    if lo < hi then a.[lo] <- 42uy

let emptyPermutation (a: byte[]) (lo: int) (hi: int) =
    Contract.Requires(not (isNull (a : _ array | null)) && 0 <= lo && lo = hi && hi <= a.Length)
    Prove.EnsuresPermutation(a)
    writeIfNonempty a lo hi
