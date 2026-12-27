#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>Any selected output bit is set exactly when the number of input occurrences of that bit is odd.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool OddMultiplicityBit(int[] nums, int bit, bool[] parity)
    {
        Prove.Assume(1 <= nums.Length && nums.Length <= 30000);
        Prove.Assume(0 <= bit && bit < 32);
        Prove.Assume(parity.Length == nums.Length + 1 && !parity[0]);
        int mask = 1 << bit;
        Prove.Assume(Contract.ForAll(0, nums.Length, i => parity[i + 1] == (parity[i] != ((nums[i] & mask) != 0))));
        int answer = new Solution().SingleNumber(nums);
        return ((answer & mask) != 0) == parity[nums.Length];
    }

    [LoopProof("SingleNumber")]
    static long SingleNumberLoop(int[] nums, int i, int unique, int bit, bool[] parity)
    {
        int mask = 1 << bit;
        Prove.Invariant(0 <= i && i <= nums.Length);
        Prove.Invariant(((unique & mask) != 0) == parity[i]);
        return nums.Length - i;
    }
}
#endif
