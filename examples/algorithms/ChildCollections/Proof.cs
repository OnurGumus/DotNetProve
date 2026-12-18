#if PROOF
static class Proof
{
    [Prove, NoThrow]
    static bool ArrayMirror(ArrayNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(ArrayNode.Children)));
        var before = Prove.TreeNodes(root);
        return Prove.Mirrored(new Solution().Mirror(root), before);
    }

    [Prove, NoThrow]
    static bool ListMirror(ListNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(ListNode.Children)));
        var before = Prove.TreeNodes(root);
        return Prove.Mirrored(new Solution().Mirror(root), before);
    }
}
#endif
