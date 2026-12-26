#if PROOF
static class Proof
{
    /// <summary>Multiply all factors before <paramref name="end"/>. An empty prefix contributes one.</summary>
    static int Prefix(int[] nums, int end)
    {
        int product = 1;
        for (int i = 0; i < end; i++)
            product = unchecked(product * nums[i]);
        return product;
    }

    /// <summary>Multiply from the last factor down to and including <paramref name="start"/>.</summary>
    static int Suffix(int[] nums, int start)
    {
        int product = 1, i = nums.Length;
        while (i > start)
        {
            i--;
            product = unchecked(product * nums[i]);
        }
        return product;
    }

    /// <summary>Omit exactly one factor by leaving a gap between two independent scans.</summary>
    /// <param name="nums">Any signed integers, including zeroes. Products wrap at 32 bits.</param>
    /// <param name="k">Any valid position. The solution never sees which one we check.</param>
    [Prove, NoThrow]
    static bool EveryProduct(int[] nums, int k)
    {
        Prove.Assume(2 <= nums.Length && nums.Length <= 100000);
        Prove.Assume(0 <= k && k < nums.Length);
        Prove.Modifies(nums, 0, 0);

        int left = Prefix(nums, k);
        int right = Suffix(nums, k + 1);
        int[] answer = new Solution().ProductExceptSelf(nums);
        return answer.Length == nums.Length && answer[k] == unchecked(left * right);
    }

    /// <summary>Connects each 32-bit step to the exact mathematical product.
    /// The problem guarantees this bound for every prefix, suffix and result.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool ExactWhenRepresentable(int x, int y)
    {
        long exact = Math.BigMul(x, y);
        Prove.Assume(int.MinValue <= exact && exact <= int.MaxValue);
        return unchecked(x * y) == exact;
    }
}
#endif
