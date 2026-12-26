#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>Compare the result with the mean of the highest-scoring full window.</summary>
    /// <remarks>The spec considers all contiguous blocks of exactly k entries.
    /// Casting before division preserves the fractional part of the winning mean.</remarks>
    [Prove, NoThrow, NoOverflow]
    static bool BestMean(int[] nums, int k)
    {
        Prove.Assume(1 <= k && k <= nums.Length && nums.Length <= 100000);
        Prove.Assume(Contract.ForAll(0, nums.Length, i => -10000 <= nums[i] && nums[i] <= 10000));
        Prove.Modifies(nums, 0, 0);

        var windows = Prove.Windows(nums, k);
        var sums = Prove.Sum(windows);
        int best = Prove.Max(sums);
        return new Solution().FindMaxAverage(nums, k) == (double)best / k;
    }
}
#endif
