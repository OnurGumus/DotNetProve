#if PROOF
static class Proof
{
    [Prove, NoThrow]
    static bool SortedUnion(ListNode? a, ListNode? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(ListNode.next)));
        Prove.Assume(Prove.Acyclic(b, nameof(ListNode.next)));
        Prove.Assume(Prove.Disjoint(a, b));
        Prove.Assume(Prove.Sorted(a, nameof(ListNode.val)));
        Prove.Assume(Prove.Sorted(b, nameof(ListNode.val)));
        var before = Prove.Nodes(a).Concat(Prove.Nodes(b));
        var result = new Solution().MergeTwoLists(a, b);
        return Prove.Sorted(result, nameof(ListNode.val)) && Prove.SameNodeSet(result, before);
    }
}
#endif
