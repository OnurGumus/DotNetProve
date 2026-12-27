#if PROOF
static class Proof
{
    /// <summary>Extending an attainable maximum dominates every legal extension by one edge.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool AlternatingExtension(int longest, int candidate)
    {
        Prove.Assume(0 <= candidate && candidate <= longest && longest < 49999);
        return Solution.Extend(longest) >= candidate + 1 &&
            Solution.Extend(longest) <= 49999 && Solution.Extend(longest) - 1 == longest;
    }

    static long Size(TreeNode? node) =>
        node == null ? 0L : 1L + Size(node.left) + Size(node.right);

    // A path ending here can continue only in the opposite direction.
    // Each child can also be the starting point of a new path.
    static int Longest(TreeNode? node, int fromLeftEdge, int fromRightEdge)
    {
        if (node == null) return 0;
        int here = Math.Max(fromLeftEdge, fromRightEdge);
        int left = Longest(node.left, fromRightEdge + 1, 0);
        int right = Longest(node.right, 0, fromLeftEdge + 1);
        return Math.Max(here, Math.Max(left, right));
    }

    [Prove, NoThrow, NoOverflow]
    static bool LongestAlternatingPath(TreeNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(TreeNode.left), nameof(TreeNode.right)));
        long size = Size(root);
        Prove.Assume(size > 0);
        Prove.Assume(size <= 50000);
        return new Solution().LongestZigZag(root!) == Longest(root, 0, 0);
    }
}
#endif
