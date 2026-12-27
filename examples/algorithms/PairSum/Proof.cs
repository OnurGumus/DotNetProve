#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    [ProofProjection]
    static int FromChain(int[] values) =>
        new Solution().PairSum(Prove.ChainWithValues<ListNode>(values, "next", "val"));

    [Prove, NoThrow, NoOverflow]
    static bool SnapshotInOrder(ListNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(ListNode.next)));
        Prove.Assume(Prove.Nodes(head).LongCount() <= 100000L);
        return Prove.SameValues(head, nameof(ListNode.val), Solution.Snapshot(head));
    }

    /// <summary>The maximum bounds every twin sum and is attained by at least one pair.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool TwinMaximum(int[] values)
    {
        Prove.Assume(2 <= values.Length && values.Length <= 100000);
        Prove.Assume(Contract.ForAll(0, values.Length, i => 1 <= values[i] && values[i] <= 100000));
        Prove.Modifies(values, 0, 0);
        int best = FromChain(values);
        return Contract.ForAll(0, values.Length / 2, i => (long)values[i] + values[values.Length - 1 - i] <= best) &&
            Contract.Exists(0, values.Length / 2, i => (long)values[i] + values[values.Length - 1 - i] == best);
    }
}
#endif
