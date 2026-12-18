#if PROOF
static class Proof
{
    [Prove, NoThrow]
    static bool DetectsCycles(ListNode? head)
    {
        bool expected = !Prove.Acyclic(head, nameof(ListNode.next));
        return new Solution().HasCycle(head) == expected;
    }
}
#endif
