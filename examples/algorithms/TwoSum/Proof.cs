#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    [Prove, NoThrow, NoOverflow]
    static bool FindsPair(int[] nums, int target, int p, int q)
    {
        Prove.Assume(nums.Length >= 2 && nums.Length <= 10000);
        Prove.Assume(-1_000_000_000 <= target && target <= 1_000_000_000);
        Prove.Assume(Contract.ForAll(0, nums.Length, t => -1_000_000_000 <= nums[t] && nums[t] <= 1_000_000_000));
        Prove.Assume(0 <= p && p < q && q < nums.Length);
        Prove.Assume((long)nums[p] + nums[q] == target);

        // The caller's array is read-only. The local dictionary can change.
        Prove.Modifies(nums, 0, 0);
        int[] pair = new Solution().TwoSum(nums, target);
        return pair.Length == 2 && 0 <= pair[0] && pair[0] < pair[1] &&
            pair[1] < nums.Length && (long)nums[pair[0]] + nums[pair[1]] == target;
    }
}
#endif
