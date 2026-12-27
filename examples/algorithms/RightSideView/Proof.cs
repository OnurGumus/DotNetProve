#if PROOF
static class Proof
{
    [Prove, NoThrow, NoOverflow]
    static bool RightmostLevels(TreeNode? root)
    {
        Prove.Assume(Prove.IsTree(root, "left", "right"));
        Prove.Assume(Prove.TreeSize(root) <= 100L);
        return Prove.RightmostValues(root, "val", new Solution().RightSideView(root));
    }
}
#endif
