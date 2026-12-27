#if PROOF
static class Proof
{
    [Prove, NoThrow, NoOverflow]
    static bool MatchingPaths(TreeNode? root, int target)
    {
        Prove.Assume(Prove.IsTree(root, "left", "right"));
        Prove.Assume(Prove.TreeSize(root) <= 1000L);
        return new Solution().PathSum(root, target) == Prove.DownwardPathCount(root, "val", target);
    }
}
#endif
