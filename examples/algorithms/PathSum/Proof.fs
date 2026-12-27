module LeetCode.PathSum.Proof

open System
open System.Collections.Generic

/// Subtracting a matching ancestor prefix leaves exactly the target, even for negative totals.
[<Prove; NoThrow; NoOverflow>]
let PathDifference (before: int64) (prefix: int64) (target: int) =
    Prove.Assume(-1000000000000L <= before && before <= 1000000000000L)
    Prove.Assume(-1000000000000L <= prefix && prefix <= 1000000000000L)
    (before = Solution.Required(prefix, target)) = (prefix - before = int64 target)

/// Compare an arbitrary lookup before, during and after a subtree.
[<Prove; NoThrow; NoOverflow>]
let BranchScope ([<DefaultComparer>] counts: Dictionary<int64, int>) (prefix: int64) (key: int64) =
    Prove.Assume(counts.Count <= 1000)
    let here = Solution.Occurrences(counts, prefix)
    Prove.Assume(0 <= here && here <= 1000)
    let before = Solution.Occurrences(counts, key)
    Solution.Enter(counts, prefix)
    let during = Solution.Occurrences(counts, key)
    Solution.Leave(counts, prefix)
    during = (if key = prefix then here + 1 else before) &&
        Solution.Occurrences(counts, key) = before
