#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>Delete the only zero, or one of the ones if there is no zero.
    /// A run of length r needs an original interval of length r + 1.</summary>
    /// <param name="nums">A nonempty binary array.</param>
    /// <param name="a">Start of any nonempty competing interval.</param>
    /// <param name="b">Exclusive end of that interval.</param>
    /// <remarks>If a deletion falls outside a run, extend the run by one
    /// neighbor and delete that neighbor instead. This covers every run.</remarks>
    [Prove, NoThrow, NoOverflow]
    static bool ExactlyOneDeletion(int[] nums, int a, int b)
    {
        Prove.Assume(1 <= nums.Length && nums.Length <= 100000);
        Prove.Assume(0 <= a && a < b && b <= nums.Length);
        Prove.Assume(Contract.ForAll(0, nums.Length, i => nums[i] == 0 || nums[i] == 1));
        Prove.Modifies(nums, 0, 0);

        int cost = nums.AsSpan(a, b - a).Count(0);
        int width = new Solution().LongestSubarray(nums) + 1;
        return 1 <= width && width <= nums.Length &&
            (cost > 1 || width >= b - a) &&
            Contract.Exists(0, nums.Length - width + 1, start =>
                nums.AsSpan(start, width).Count(0) <= 1);
    }
}
#endif
