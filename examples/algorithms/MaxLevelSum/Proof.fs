module LeetCode.MaxLevelSum.Proof

[<Prove; NoThrow; NoOverflow>]
let PeakLevel (root: TreeNode) =
    Prove.Assume(Prove.IsTree(root, "left", "right"))
    Prove.Assume(Prove.TreeSize(root) <= 10000L)
    Prove.Assume(Prove.NonemptyTreeValues(root, "val", 100000))
    Solution().MaxLevelSum(root) = Prove.FirstMaximumLevel(root, "val")
