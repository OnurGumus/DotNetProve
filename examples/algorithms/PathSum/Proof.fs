module LeetCode.PathSum.Proof

[<Prove; NoThrow; NoOverflow>]
let MatchingPaths (root: TreeNode) (target: int) =
    Prove.Assume(Prove.IsTree(root, "left", "right"))
    Prove.Assume(Prove.TreeSize(root) <= 1000L)
    Solution().PathSum(root, target) = Prove.DownwardPathCount(root, "val", target)
