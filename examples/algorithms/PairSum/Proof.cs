#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>The maximum bounds every twin sum and is attained by at least one pair.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool TwinMaximum(int[] values)
    {
        Prove.Assume(2 <= values.Length && values.Length <= 100000);
        Prove.Assume(Contract.ForAll(0, values.Length, i => 1 <= values[i] && values[i] <= 100000));
        Prove.Modifies(values, 0, 0);
        int best = Solution.Maximum(values);
        return Contract.ForAll(0, values.Length / 2, i => (long)values[i] + values[values.Length - 1 - i] <= best) &&
            Contract.Exists(0, values.Length / 2, i => (long)values[i] + values[values.Length - 1 - i] == best);
    }

    [LoopProof("Maximum")]
    static long MaximumLoop(int[] values, int[] sums, int i)
    {
        Prove.Invariant(0 <= i && i <= sums.Length);
        Prove.Invariant(Contract.ForAll(0, i, j => sums[j] == (long)values[j] + values[values.Length - 1 - j]));
        return sums.Length - i;
    }
}
#endif
