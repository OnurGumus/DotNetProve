#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    [ProofProjection]
    static bool FromTrees(int[] a, int[] b) =>
        new Solution().LeafSimilar(Prove.TreeWithLeaves<TreeNode>(a, "left", "right", "val"),
            Prove.TreeWithLeaves<TreeNode>(b, "left", "right", "val"));

    [Prove, NoThrow, NoOverflow]
    static bool LeavesLeftToRight(TreeNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(TreeNode.left), nameof(TreeNode.right)));
        Prove.Assume(Prove.TreeSize(root) <= 200L);
        return Prove.SameLeafValues(root, nameof(TreeNode.val), Solution.Leaves(root));
    }

    /// <summary>The comparison accepts exactly sequences with equal lengths and corresponding entries.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool LeafOrder(int[] a, int[] b)
    {
        Prove.Modifies(a, 0, 0);
        Prove.Modifies(b, 0, 0);
        Prove.Assume(a.Length <= 200 && b.Length <= 200);
        return FromTrees(a, b) == (a.Length == b.Length &&
            Contract.ForAll(0, a.Length, i => a[i] == b[i]));
    }
}
#endif
