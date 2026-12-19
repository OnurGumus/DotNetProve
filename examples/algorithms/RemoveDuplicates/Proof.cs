#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    [Prove, NoThrow, NoOverflow]
    static bool DistinctPrefix(int[] nums, int value)
    {
        Prove.Assume(nums.Length >= 1 && nums.Length <= 30_000);
        Prove.Assume(Contract.ForAll(0, nums.Length, t => t == 0 || nums[t - 1] <= nums[t]));

        // Membership agrees for every value. Strict order then gives exactly
        // one copy of each original value and fixes the returned length.
        bool absent = Contract.ForAll(0, nums.Length, t => nums[t] != value);
        int k = new Solution().RemoveDuplicates(nums);
        return 1 <= k && k <= nums.Length &&
            Contract.ForAll(0, k, t => t == 0 || nums[t - 1] < nums[t]) &&
            absent == Contract.ForAll(0, k, t => nums[t] != value);
    }
}
#endif
