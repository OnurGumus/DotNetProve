#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>Slot i sums the entries strictly before index i. The last
    /// slot therefore contains the sum of the whole array.</summary>
    static int[] PrefixSums(int[] nums)
    {
        var sums = new int[nums.Length + 1];
        for (int i = 0; i < nums.Length; i++)
            sums[i + 1] = sums[i] + nums[i];
        return sums;
    }

    /// <summary>Exclude the pivot itself by subtracting the prefix ending
    /// just after it. An empty side has sum zero.</summary>
    static bool Balanced(int[] sums, int i) =>
        sums[i] == (long)sums[sums.Length - 1] - sums[i + 1];

    /// <summary>Every earlier index must fail. When the answer is −1,
    /// this check covers the entire array.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool FirstPivot(int[] nums)
    {
        Prove.Assume(1 <= nums.Length && nums.Length <= 10000);
        Prove.Assume(Contract.ForAll(0, nums.Length, j => -1000 <= nums[j] && nums[j] <= 1000));
        Prove.Modifies(nums, 0, 0);

        var sums = PrefixSums(nums);
        int result = new Solution().PivotIndex(nums);
        return (result == -1 || 0 <= result && result < nums.Length && Balanced(sums, result)) &&
            Contract.ForAll(0, result == -1 ? nums.Length : result, i => !Balanced(sums, i));
    }
}
#endif
