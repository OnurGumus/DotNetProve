#if PROOF
static class Proof
{
    /// <summary>Reverse the slots of each array, including any gaps between children.</summary>
    [Prove, NoThrow]
    static bool ArrayMirror(ArrayNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(ArrayNode.Children)));
        var before = Prove.TreeNodes(root);
        return Prove.PermutedChildren(new Solution().Mirror(root), before, ChildOrder.Reverse);
    }

    /// <summary>Each list has its own length, so each node reverses a different range.</summary>
    [Prove, NoThrow]
    static bool ListMirror(ListNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(ListNode.Children)));
        var before = Prove.TreeNodes(root);
        return Prove.PermutedChildren(new Solution().Mirror(root), before, ChildOrder.Reverse);
    }
}
#endif
