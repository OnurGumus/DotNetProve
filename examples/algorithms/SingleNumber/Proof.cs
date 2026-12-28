#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>At every prefix, keep a bit exactly when it has appeared an odd number of times.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool OddMultiplicityBit(int[] nums, int[] parity)
    {
        Prove.Assume(1 <= nums.Length && nums.Length <= 30000);
        Prove.Assume(parity.Length == nums.Length + 1 && parity[0] == 0);
        // Bits set in both operands cancel. Keep those in just one operand.
        Prove.Assume(Contract.ForAll(0, nums.Length, i =>
            parity[i + 1] == ((parity[i] & ~nums[i]) | (nums[i] & ~parity[i]))));
        return new Solution().SingleNumber(nums) == parity[nums.Length];
    }
}
#endif
