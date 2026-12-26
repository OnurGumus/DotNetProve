module LeetCode.PathSum.Proof

open System

/// Subtracting a matching ancestor prefix leaves exactly the target, even for negative totals.
[<Prove; NoThrow; NoOverflow>]
let PathDifference (before: int64) (prefix: int64) (target: int) =
    Prove.Assume(-1000000000000L <= before && before <= 1000000000000L)
    Prove.Assume(-1000000000000L <= prefix && prefix <= 1000000000000L)
    (before = Solution.Required(prefix, target)) = (prefix - before = int64 target)
