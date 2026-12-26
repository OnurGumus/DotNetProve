#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>Compare only real neighbors. A singleton is a peak even at the minimum representable integer.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool StrictPeak(int[] nums)
    {
        Prove.Assume(1 <= nums.Length && nums.Length <= 1000);
        Prove.Assume(Contract.ForAll(1, nums.Length, i => nums[i - 1] != nums[i]));
        Prove.Modifies(nums, 0, 0);
        int p = new Solution().FindPeakElement(nums);
        return 0 <= p && p < nums.Length && (p == 0 || nums[p] > nums[p - 1]) &&
            (p == nums.Length - 1 || nums[p] > nums[p + 1]);
    }
}
#endif
