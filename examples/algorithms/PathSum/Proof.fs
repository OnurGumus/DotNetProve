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

let rec private size (node: TreeNode) =
    if isNull node then 0L
    else 1L + size node.left + size node.right

let private matches (starts: seq<int64>) (finish: int64) (target: int) =
    Linq.Enumerable.Count(starts, fun start -> finish - start = int64 target)

/// Each earlier prefix gives one possible start for a nonempty path ending here.
let rec private countFrom (node: TreeNode) (target: int) (before: int64) (starts: seq<int64>) =
    if isNull node then 0
    else
        let finish = before + int64 node.``val``
        let next = Linq.Enumerable.Append(starts, finish)
        matches starts finish target +
        countFrom node.left target finish next +
        countFrom node.right target finish next

[<Prove; NoThrow; NoOverflow>]
let CountPaths (root: TreeNode) (target: int) =
    Prove.Assume(Prove.IsTree(root, nameof root.left, nameof root.right))
    Prove.Assume(size root <= 1000L)
    Solution().PathSum(root, target) = countFrom root target 0L [| 0L |]
