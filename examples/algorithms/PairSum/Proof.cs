#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    // Every finite input list is represented by its values in order.
    static ListNode? Chain(int[] values)
    {
        ListNode? head = null;
        for (int i = values.Length - 1; i >= 0; i--)
            head = new ListNode(values[i], head);
        return head;
    }

    /// <summary>The maximum bounds every twin sum and is attained by at least one pair.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool TwinMaximum(int[] values)
    {
        Prove.Assume(2 <= values.Length && values.Length <= 100000);
        Prove.Assume(Contract.ForAll(0, values.Length, i => 1 <= values[i] && values[i] <= 100000));
        Prove.Modifies(values, 0, 0);
        int best = new Solution().PairSum(Chain(values)!);
        return Contract.ForAll(0, values.Length / 2, i => (long)values[i] + values[values.Length - 1 - i] <= best) &&
            Contract.Exists(0, values.Length / 2, i => (long)values[i] + values[values.Length - 1 - i] == best);
    }
}
#endif
