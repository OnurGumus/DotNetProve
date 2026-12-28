#if PROOF
static class Proof
{
    /// <summary>The threshold dominates every ancestor and equals the current value exactly for good nodes.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool AncestorThreshold(int previous, int value, int ancestor)
    {
        Prove.Assume(ancestor <= previous);
        return Solution.Peak(previous, value) >= ancestor &&
            (Solution.Peak(previous, value) == value) == (previous <= value) &&
            (previous <= value || Solution.Peak(previous, value) == previous);
    }

    static long Size(TreeNode? node) =>
        node == null ? 0L : 1L + Size(node.left) + Size(node.right);

    // Count the root exactly when no ancestor is greater.
    static int Count(TreeNode? node, int greatest)
    {
        if (node == null) return 0;
        int here = node.val >= greatest ? 1 : 0;
        int next = node.val > greatest ? node.val : greatest;
        return here + Count(node.left, next) + Count(node.right, next);
    }

    [Prove, NoThrow, NoOverflow]
    static bool CountMatchesPaths(TreeNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(TreeNode.left), nameof(TreeNode.right)));
        long size = Size(root);
        Prove.Assume(size > 0);
        Prove.Assume(size <= 100000);
        return new Solution().GoodNodes(root!) == Count(root, int.MinValue);
    }
}
#endif
