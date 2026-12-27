#if PROOF
static class Proof
{
    [Prove, NoThrow, NoOverflow]
    static bool PeakLevel(TreeNode? root)
    {
        Prove.Assume(Prove.IsTree(root, "left", "right"));
        Prove.Assume(Prove.TreeSize(root) <= 10000L);
        Prove.Assume(Prove.NonemptyTreeValues(root, "val", 100000));
        return new Solution().MaxLevelSum(root!) == Prove.FirstMaximumLevel(root, "val");
    }
}
#endif
