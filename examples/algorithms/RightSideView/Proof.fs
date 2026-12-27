module LeetCode.RightSideView.Proof

[<Prove; NoThrow; NoOverflow>]
let RightmostLevels (root: TreeNode) =
    Prove.Assume(Prove.IsTree(root, "left", "right"))
    Prove.Assume(Prove.TreeSize(root) <= 100L)
    Prove.RightmostValues(root, "val", Solution().RightSideView(root))
