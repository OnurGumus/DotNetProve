#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>Checks the returned count and the flag for an arbitrary child.</summary>
    /// <remarks>The specification compares the child with every starting count.
    /// This lets the prover check the optimization of computing the maximum once.</remarks>
    [Prove, NoThrow, NoOverflow]
    static bool EveryChild(int[] candies, int extra, int child)
    {
        Prove.Assume(2 <= candies.Length && candies.Length <= 100);
        Prove.Assume(Contract.ForAll(0, candies.Length, i => 1 <= candies[i] && candies[i] <= 100));
        Prove.Assume(1 <= extra && extra <= 50);
        Prove.Assume(0 <= child && child < candies.Length);
        Prove.Modifies(candies, 0, 0);

        IList<bool> result = new Solution().KidsWithCandies(candies, extra);
        return result.Count == candies.Length && result[child] ==
            Contract.ForAll(0, candies.Length, i => candies[child] + extra >= candies[i]);
    }
}
#endif
