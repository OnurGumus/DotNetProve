#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>A middle position needs a smaller value on its left and
    /// a larger value on its right. Neither neighbor has to be adjacent.</summary>
    /// <param name="nums">Any legal input, including duplicates and both integer extremes.</param>
    /// <remarks>The ranges enforce index order. Direct comparisons enforce
    /// strict value order without risking overflow from subtraction.</remarks>
    [Prove, NoThrow, NoOverflow]
    static bool ExactlyWhenPresent(int[] nums)
    {
        Prove.Assume(1 <= nums.Length && nums.Length <= 500000);
        Prove.Modifies(nums, 0, 0);

        bool expected = Contract.Exists(0, nums.Length, j =>
            Contract.Exists(0, j, i => nums[i] < nums[j]) &&
            Contract.Exists(j + 1, nums.Length, k => nums[j] < nums[k]));
        return new Solution().IncreasingTriplet(nums) == expected;
    }
}
#endif
