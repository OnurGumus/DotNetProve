#if PROOF
static class Proof
{
    /// <summary>Strict order makes a key unique. Return its node, or null exactly when absent.</summary>
    [Prove, NoThrow]
    static bool FindsOriginalNode(TreeNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(TreeNode.left), nameof(TreeNode.right)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(TreeNode.val)));
        bool present = Prove.TreeKeys(root, nameof(TreeNode.val)).Contains(key);
        var result = new Solution().SearchBST(root, key);
        return result == null ? !present : present && result.val == key;
    }
}
#endif
