module LeetCode.LowestCommonAncestor.Proof

[<Prove; NoThrow; NoOverflow>]
let DeepestSharedNode (root: TreeNode) (p: TreeNode) (q: TreeNode) =
    Prove.Assume(Prove.IsTree(root, "left", "right"))
    Prove.Assume(Prove.TreeSize(root) <= 100000L)
    Prove.Assume(Prove.DistinctTreeMembers(root, p, q))
    Prove.IsLowestCommonAncestor(root, p, q, Solution().LowestCommonAncestor(root, p, q))
