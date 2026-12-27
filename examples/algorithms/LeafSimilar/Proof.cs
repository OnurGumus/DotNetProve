#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>The comparison accepts exactly sequences with equal lengths and corresponding entries.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool LeafOrder(int[] a, int[] b)
    {
        Prove.Assume(a.Length <= 200 && b.Length <= 200);
        return Solution.Same(a, b) == (a.Length == b.Length &&
            Contract.ForAll(0, a.Length, i => a[i] == b[i]));
    }

    static long Size(TreeNode? node) =>
        node == null ? 0L : 1L + Size(node.left) + Size(node.right);

    [Prove, NoThrow, NoOverflow]
    static bool CompareTraversals(TreeNode? a, TreeNode? b)
    {
        Prove.Assume(Prove.IsTree(a, nameof(TreeNode.left), nameof(TreeNode.right)));
        Prove.Assume(Prove.IsTree(b, nameof(TreeNode.left), nameof(TreeNode.right)));
        long n = Size(a);
        Prove.Assume(n > 0);
        Prove.Assume(n <= 200);
        long m = Size(b);
        Prove.Assume(m > 0);
        Prove.Assume(m <= 200);
        return new Solution().LeafSimilar(a!, b!) ==
            Enumerable.SequenceEqual(
                Prove.TreeValues(a, nameof(TreeNode.val), TreeOrder.Leaves),
                Prove.TreeValues(b, nameof(TreeNode.val), TreeOrder.Leaves));
    }
}
#endif
