#if PROOF
static class Proof
{
    /// <summary>Subtracting a matching ancestor prefix leaves exactly the target, even for negative totals.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool PathDifference(long before, long prefix, int target)
    {
        Prove.Assume(-1000000000000L <= before && before <= 1000000000000L);
        Prove.Assume(-1000000000000L <= prefix && prefix <= 1000000000000L);
        return (before == Solution.Required(prefix, target)) == (prefix - before == target);
    }

    /// <summary>Compare an arbitrary lookup before, during and after a subtree.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool BranchScope([DefaultComparer] Dictionary<long, int> counts, long prefix, long key)
    {
        Prove.Assume(counts.Count <= 1000);
        int here = Solution.Occurrences(counts, prefix);
        Prove.Assume(0 <= here && here <= 1000);
        int before = Solution.Occurrences(counts, key);
        Solution.Enter(counts, prefix);
        int during = Solution.Occurrences(counts, key);
        Solution.Leave(counts, prefix);
        return during == (key == prefix ? here + 1 : before) &&
            Solution.Occurrences(counts, key) == before;
    }

    static long Size(TreeNode? node) =>
        node == null ? 0L : 1L + Size(node.left) + Size(node.right);

    static int Matches(IEnumerable<long> starts, long end, int target) =>
        starts.Count(start => end - start == target);

    // Each earlier prefix gives one possible start for a nonempty path ending here.
    static int CountFrom(TreeNode? node, int target, long before, IEnumerable<long> starts)
    {
        if (node == null) return 0;
        long end = before + node.val;
        var next = starts.Append(end);
        return Matches(starts, end, target) +
            CountFrom(node.left, target, end, next) +
            CountFrom(node.right, target, end, next);
    }

    [Prove, NoThrow, NoOverflow]
    static bool CountPaths(TreeNode? root, int target)
    {
        Prove.Assume(Prove.IsTree(root, nameof(TreeNode.left), nameof(TreeNode.right)));
        Prove.Assume(Size(root) <= 1000);
        return new Solution().PathSum(root, target) ==
            CountFrom(root, target, 0L, new long[] { 0L });
    }
}
#endif
