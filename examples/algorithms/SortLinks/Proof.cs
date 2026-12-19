#if PROOF
static class Proof
{
    [Prove, NoThrow]
    static bool SortedPermutation(ListNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(ListNode.next)));
        var before = Prove.Nodes(head);
        var result = new Solution().SortList(head);
        return Prove.Sorted(result, nameof(ListNode.val)) && Prove.SameNodeSet(result, before);
    }
}
#endif
