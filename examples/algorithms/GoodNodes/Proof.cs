#if PROOF
static class Proof
{
    /// <summary>The threshold dominates every ancestor and equals the current value exactly for good nodes.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool AncestorThreshold(int previous, int value, int ancestor)
    {
        Prove.Assume(ancestor <= previous);
        return System.Math.Max(previous, value) >= ancestor &&
            (System.Math.Max(previous, value) == value) == (previous <= value) &&
            (previous <= value || System.Math.Max(previous, value) == previous);
    }

    [Prove, NoThrow, NoOverflow]
    static bool GoodNodesTraversal(TreeNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(TreeNode.left), nameof(TreeNode.right)));
        Prove.Assume(Prove.TreeSize(root) <= 100000L);
        return new Solution().GoodNodes(root) == Prove.PathMaximumCount(root, nameof(TreeNode.val));
    }
}
#endif
