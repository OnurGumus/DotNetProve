#if PROOF
static class Proof
{
    [Prove, NoThrow]
    static bool MirrorsEveryNode(TreeNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(TreeNode.left), nameof(TreeNode.right)));
        var before = Prove.TreeNodes(root);
        return Prove.Mirrored(new Solution().InvertTree(root), before);
    }
}
#endif
