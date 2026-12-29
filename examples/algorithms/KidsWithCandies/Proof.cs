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
        Prove.Assume(Prove.LengthBetween(candies, 2, 100));
        Prove.Assume(Prove.AllBetween(candies, 1, 100));
        Prove.Assume(1 <= extra && extra <= 50);
        Prove.Assume(0 <= child && child < candies.Length);
        Prove.ReadOnly(candies);

        IList<bool> result = new Solution().KidsWithCandies(candies, extra);
        return result.Count == candies.Length && result[child] ==
            Contract.ForAll(0, candies.Length, i => candies[child] + extra >= candies[i]);
    }
}
#endif
