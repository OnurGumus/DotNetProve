#if PROOF
static class Proof
{
    /// <summary>At every node the old right child becomes the new left child, and vice versa.</summary>
    [Prove, NoThrow]
    static bool MirrorsEveryNode(TreeNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(TreeNode.left), nameof(TreeNode.right)));
        var before = Prove.TreeNodes(root);
        return Prove.PermutedChildren(new Solution().InvertTree(root), before,
            nameof(TreeNode.right), nameof(TreeNode.left));
    }
}
#endif
