#if PROOF
static class Proof
{
    [Prove, NoThrow]
    static bool MatchesInOrder(TreeNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(TreeNode.left), nameof(TreeNode.right)));
        bool expected = Prove.StrictlyIncreasingInOrder(root, nameof(TreeNode.val));
        return new Solution().IsValidBST(root) == expected;
    }
}
#endif
