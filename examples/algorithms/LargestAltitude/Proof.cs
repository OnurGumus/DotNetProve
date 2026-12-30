#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>No point is higher, and some point reaches the result.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool HighestPoint(int[] gain)
    {
        Prove.Assume(1 <= gain.Length && gain.Length <= 100);
        Prove.Assume(Contract.ForAll(0, gain.Length, i => -100 <= gain[i] && gain[i] <= 100));
        Prove.ReadOnly(gain);

        var heights = Prove.PrefixSums(gain);
        int result = new Solution().LargestAltitude(gain);
        return Contract.ForAll(0, heights.Length, k => heights[k] <= result) &&
            Contract.Exists(0, heights.Length, k => heights[k] == result);
    }
}
#endif
