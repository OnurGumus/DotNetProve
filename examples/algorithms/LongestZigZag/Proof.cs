#if PROOF
static class Proof
{
    /// <summary>Extending an attainable maximum dominates every legal extension by one edge.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool AlternatingExtension(int longest, int candidate)
    {
        Prove.Assume(0 <= candidate && candidate <= longest && longest < 49999);
        int extended = longest + 1;
        return extended >= candidate + 1 && extended <= 49999 && extended - 1 == longest;
    }

    [Prove, NoThrow, NoOverflow]
    static bool LongestZigZagTraversal(TreeNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(TreeNode.left), nameof(TreeNode.right)));
        Prove.Assume(Prove.TreeSize(root) <= 50000L);
        return new Solution().LongestZigZag(root) == Prove.LongestAlternatingPath(root);
    }
}
#endif
