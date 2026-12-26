#if PROOF
using System.Linq;

static class Proof
{
    /// <summary>Leave every original object before and after the middle in order.</summary>
    [Prove, NoThrow]
    static bool RemovesExactlyMiddle(ListNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(ListNode.next)));
        var nodes = Prove.Nodes(head);
        int middle = nodes.Count() / 2;
        var expected = nodes.Take(middle).Concat(nodes.Skip(middle).Skip(1));
        return Prove.SameNodes(new Solution().DeleteMiddle(head), expected);
    }
}
#endif
