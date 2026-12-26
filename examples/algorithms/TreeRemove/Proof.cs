#if PROOF
static class Proof
{
    /// <summary>Checks both search order and the exact set of surviving keys.</summary>
    /// <remarks>Order alone would allow losing a whole subtree. Set equality
    /// alone would allow a duplicate successor. Together they permit any valid shape.</remarks>
    [Prove, NoThrow]
    static bool PreservesOtherKeys(TreeNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(TreeNode.left), nameof(TreeNode.right)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(TreeNode.val)));
        var expected = Prove.TreeKeys(root, nameof(TreeNode.val));
        expected.Remove(key);
        var result = new Solution().DeleteNode(root, key);
        return Prove.StrictlyIncreasingInOrder(result, nameof(TreeNode.val))
            && expected.SetEquals(Prove.TreeKeys(result, nameof(TreeNode.val)));
    }
}
#endif
