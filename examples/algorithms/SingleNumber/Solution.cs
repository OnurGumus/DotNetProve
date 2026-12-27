/// <summary>LeetCode 136. Fold the array with XOR so duplicate bits cancel.</summary>
public class Solution
{
    /// <summary>Each bit toggles once per occurrence. The two copies of any pair restore it.</summary>
#if PROOF
    // Observe one arbitrary bit through the scan without using it in the computation.
    public int SingleNumber(int[] nums, int mask, bool[] parity)
#else
    public int SingleNumber(int[] nums)
#endif
    {
        int unique = 0;
        for (int i = 0; i < nums.Length; i++)
        {
#if PROOF
            Prove.Invariant(((unique & mask) != 0) == parity[i]);
#endif
            unique ^= nums[i];
        }
        return unique;
    }
}
