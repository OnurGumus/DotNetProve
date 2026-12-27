module LeetCode.LongestZigZag.Proof

open System

/// Extending an attainable maximum dominates every legal extension by one edge.
[<Prove; NoThrow; NoOverflow>]
let AlternatingExtension (longest: int) (candidate: int) =
    Prove.Assume(0 <= candidate && candidate <= longest && longest < 49999)
    let extended = longest + 1
    extended >= candidate + 1 && extended <= 49999 && extended - 1 = longest

[<Prove; NoThrow; NoOverflow>]
let LongestZigZagTraversal (root: TreeNode) =
    Prove.Assume(Prove.IsTree(root, "left", "right"))
    Prove.Assume(Prove.TreeSize(root) <= 50000L)
    int64 (Solution().LongestZigZag(root)) = Prove.LongestAlternatingPath(root)
