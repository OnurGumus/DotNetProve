module LeetCode.MaxArea.Proof

open System
open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

/// Water reaches the lower of the two tops.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let private area (h: int[]) a b = (b-a) * Math.Min(h[a], h[b])

/// Enumerating all distinct pairs includes those the efficient scan skips.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let private allPairs (h: int[]) =
    let mutable best = 0
    let mutable a = 0
    while a < h.Length do
        let mutable b = a + 1
        while b < h.Length do
            best <- Math.Max(best, area h a b)
            b <- b + 1
        a <- a + 1
    best

/// Exact equality rules out an unattainable overestimate as well as a missed pair.
[<Prove; NoThrow; NoOverflow>]
let BestContainer (height: int[]) =
    Prove.Assume(Prove.LengthBetween(height, 2, 100000))
    Prove.Assume(Prove.AllBetween(height, 0, 10000))
    Prove.ReadOnly(height)
    let expected = allPairs height
    Solution().MaxArea(height) = expected
