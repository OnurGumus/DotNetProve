module LeetCode.GoodNodes.Proof

open System

/// The threshold dominates every ancestor and equals the current value exactly for good nodes.
[<Prove; NoThrow; NoOverflow>]
let AncestorThreshold (previous: int) (value: int) (ancestor: int) =
    Prove.Assume(ancestor <= previous)
    System.Math.Max(previous, value) >= ancestor &&
        (System.Math.Max(previous, value) = value) = (previous <= value) &&
        (previous <= value || System.Math.Max(previous, value) = previous)

[<Prove; NoThrow; NoOverflow>]
let GoodNodesTraversal (root: TreeNode) =
    Prove.Assume(Prove.IsTree(root, "left", "right"))
    Prove.Assume(Prove.TreeSize(root) <= 100000L)
    int64 (Solution().GoodNodes(root)) = Prove.PathMaximumCount(root, "val")
