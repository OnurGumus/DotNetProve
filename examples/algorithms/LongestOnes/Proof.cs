#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>Some interval of the reported length must fit the budget.
    /// Every longer interval must contain more than k zeroes.</summary>
    /// <param name="nums">A nonempty binary array.</param>
    /// <param name="k">The number of zeroes we may flip.</param>
    /// <param name="a">Start of any competing interval, including an empty one.</param>
    /// <param name="b">Exclusive end of that interval.</param>
    [Prove, NoThrow, NoOverflow]
    static bool LongestAffordable(int[] nums, int k, int a, int b)
    {
        Prove.Assume(1 <= nums.Length && nums.Length <= 100000 && 0 <= k && k <= nums.Length);
        Prove.Assume(0 <= a && a <= b && b <= nums.Length);
        Prove.Assume(Contract.ForAll(0, nums.Length, i => nums[i] == 0 || nums[i] == 1));
        Prove.Modifies(nums, 0, 0);

        int cost = nums.AsSpan(a, b - a).Count(0);
        int length = new Solution().LongestOnes(nums, k);
        return 0 <= length && length <= nums.Length &&
            (cost > k || length >= b - a) &&
            Contract.Exists(0, nums.Length - length + 1, start =>
                nums.AsSpan(start, length).Count(0) <= k);
    }
}
#endif
