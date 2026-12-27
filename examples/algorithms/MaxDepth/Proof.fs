module LeetCode.MaxDepth.Proof

/// Every tree with at most 10,000 nodes satisfies this height bound.
[<Prove; NoThrow; NoOverflow>]
let LongestPath (root: TreeNode) =
    Prove.Assume(Prove.IsTree(root, nameof root.left, nameof root.right))
    Prove.Assume(Prove.TreeHeight(root) <= 10000L)
    int64 (Solution().MaxDepth(root)) = Prove.TreeHeight(root)
