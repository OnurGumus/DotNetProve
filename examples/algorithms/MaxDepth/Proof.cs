#if PROOF
static class Proof
{
    /// <summary>An extended path attains the reported height and neither child can extend farther.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool LongestExtension(int left, int right)
    {
        Prove.Assume(0 <= left && left <= 9999 && 0 <= right && right <= 9999);
        return Solution.Height(left, right) > left && Solution.Height(left, right) > right &&
            (Solution.Height(left, right) == left + 1 || Solution.Height(left, right) == right + 1);
    }

    // Count the root on each candidate path before choosing the longer one.
    static long LongestPath(TreeNode? node)
    {
        if (node == null) return 0;
        long left = 1 + LongestPath(node.left);
        long right = 1 + LongestPath(node.right);
        return left >= right ? left : right;
    }

    [Prove, NoThrow, NoOverflow]
    static bool DepthMatchesLongestPath(TreeNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(TreeNode.left), nameof(TreeNode.right)));
        long expected = LongestPath(root);
        Prove.Assume(expected <= 10000);
        return new Solution().MaxDepth(root) == expected;
    }
}
#endif
