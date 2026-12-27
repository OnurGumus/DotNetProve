#if PROOF
using System.Linq;
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>Count positions, so equal values occupy consecutive ranks.</summary>
    static int Rank(int[] nums, int limit) => nums.Count(x => x > limit);

    /// <summary>The kth entry has fewer than k strictly larger entries,
    /// but counting ties brings it to at least k.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool ThresholdRank(int[] nums, int k)
    {
        Prove.Assume(1 <= k && k <= nums.Length && nums.Length <= 100000);
        Prove.Assume(Contract.ForAll(0, nums.Length, i => -10000 <= nums[i] && nums[i] <= 10000));
        Prove.Modifies(nums, 0, 0);
        int value = new Solution().FindKthLargest(nums, k);
        return -10000 <= value && value <= 10000 &&
            Rank(nums, value) < k && Rank(nums, value - 1) >= k;
    }

    [LoopProof("FindKthLargest")]
    static long FindKthLargestLoop(int[] nums, int k, int low, int high)
    {
        Prove.Invariant(-10000 <= low && low < high && high <= 10001);
        Prove.Invariant(Solution.Above(nums, low - 1) >= k);
        Prove.Invariant(Solution.Above(nums, high - 1) < k);
        return checked(high - low);
    }
}
#endif
