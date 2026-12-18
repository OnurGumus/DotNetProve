#if PROOF
static class Proof
{
    [Prove, NoThrow]
    static bool FirstSharedNode(ListNode? a, ListNode? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(ListNode.next)));
        Prove.Assume(Prove.Acyclic(b, nameof(ListNode.next)));
        var expected = Prove.Nodes(a)
            .Intersect<ListNode>(Prove.Nodes(b), ReferenceEqualityComparer.Instance)
            .FirstOrDefault();
        return ReferenceEquals(new Solution().GetIntersectionNode(a, b), expected);
    }
}
#endif
