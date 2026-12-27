module LeetCode.LeafSimilar.Proof

open System
open System.Diagnostics.Contracts

/// The comparison accepts exactly sequences with equal lengths and corresponding entries.
[<Prove; NoThrow; NoOverflow>]
let LeafOrder (a: int[]) (b: int[]) =
    Prove.Assume(a.Length <= 200 && b.Length <= 200)
    Solution.Same(a, b) = (a.Length = b.Length &&
        Contract.ForAll(0, a.Length, fun i -> a[i] = b[i]))
