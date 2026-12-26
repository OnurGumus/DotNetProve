#if PROOF
static class Proof
{
    /// <summary>Every nonzero occurrence reaches its own destination, and the rest are zeroes.</summary>
    /// <param name="nums">Any valid input, including duplicates and signed integer extremes.</param>
    /// <param name="k">An arbitrary input position, also used to check the output suffix.</param>
    /// <remarks>Subtracting earlier zeroes from k counts exactly the values ahead of
    /// this occurrence. Save both counts before the in-place writes change the input.</remarks>
    [Prove, NoThrow, NoOverflow]
    static bool StableOrder(int[] nums, int k)
    {
        Prove.Assume(1 <= nums.Length && nums.Length <= 10000);
        Prove.Assume(0 <= k && k < nums.Length);
        int original = nums[k];
        int rank = k - nums.AsSpan(0, k).Count(0);
        int count = nums.Length - nums.AsSpan().Count(0);

        new Solution().MoveZeroes(nums);

        return 0 <= count && count <= nums.Length &&
            (original == 0 || 0 <= rank && rank < count && nums[rank] == original) &&
            (k < count || nums[k] == 0);
    }
}
#endif
