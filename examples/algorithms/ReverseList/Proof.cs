#if PROOF
static class Proof
{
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
