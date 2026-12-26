#if PROOF
using System.Linq;

static class Proof
{
    /// <summary>The first node has index zero. Keep the order within each group.</summary>
    [Prove, NoThrow]
    static bool StablePositions(ListNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(ListNode.next)));
        var nodes = Prove.Nodes(head);
        var odd = nodes.Where((_, i) => i % 2 == 0);
        var even = nodes.Where((_, i) => i % 2 == 1);
        return Prove.SameNodes(new Solution().OddEvenList(head), odd.Concat(even));
    }
}
#endif
