#if PROOF
static class Proof
{
    // The problem allows at most 10,000 nodes. Bounding only the longest
    // path also covers wider trees with more nodes.
    [Prove, NoThrow, NoOverflow]
    static bool LongestPath(TreeNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(TreeNode.left), nameof(TreeNode.right)));
        Prove.Assume(Prove.TreeHeight(root) <= 10000L);
        return new Solution().MaxDepth(root) == Prove.TreeHeight(root);
    }
}
#endif
