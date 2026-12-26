#if PROOF
static class Proof
{
    /// <summary>Checks node identities and their exact order, even when values repeat.</summary>
    /// <remarks>Take the snapshot before rewiring. Following the old head
    /// afterwards would show only the new tail.</remarks>
    [Prove, NoThrow]
    static bool ReversesNodes(ListNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(ListNode.next)));
        var before = Prove.Nodes(head);
        var result = new Solution().ReverseList(head);
        return Prove.SameNodes(result, before.Reverse());
    }
}
#endif
