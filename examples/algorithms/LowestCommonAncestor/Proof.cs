#if PROOF
static class Proof
{
    [Prove, NoThrow, NoOverflow]
    static bool DeepestSharedNode(TreeNode? root, TreeNode? p, TreeNode? q)
    {
        Prove.Assume(Prove.IsTree(root, "left", "right"));
        Prove.Assume(Prove.TreeSize(root) <= 100000L);
        Prove.Assume(Prove.DistinctTreeMembers(root, p, q));
        return Prove.IsLowestCommonAncestor(root, p, q, new Solution().LowestCommonAncestor(root!, p!, q!));
    }
}
#endif
