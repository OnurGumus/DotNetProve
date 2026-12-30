#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>At every prefix, keep a bit exactly when it has appeared an odd number of times.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool OddMultiplicityBit(int[] nums, int[] parity, int bit)
    {
        Prove.Assume(Prove.LengthBetween(nums, 1, 30000));
        Prove.Assume(parity.Length == nums.Length + 1 && parity[0] == 0);
        Prove.Assume(0 <= bit && bit < 32);
        Prove.ReadOnly(nums);
        // Bits set in both operands cancel. Keep those in just one operand.
        Prove.Assume(Contract.ForAll(0, nums.Length, i =>
            parity[i + 1] == ((parity[i] & ~nums[i]) | (nums[i] & ~parity[i]))));
        int answer = new Solution().SingleNumber(nums);
        Contract.Assert(answer == parity[nums.Length]);

        // Count one arbitrary bit in the original input, including the sign bit.
        int count = 0;
        for (int i = 0; i < nums.Length; i++)
        {
            Prove.Invariant(0 <= count && count <= i);
            Prove.Invariant((count & 1) == ((parity[i] >> bit) & 1));
            count += (nums[i] >> bit) & 1;
        }
        return ((answer >> bit) & 1) == count % 2;
    }
}
#endif
