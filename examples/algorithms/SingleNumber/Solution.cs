/// <summary>LeetCode 136. Fold the array with XOR so duplicate bits cancel.</summary>
public class Solution
{
    /// <summary>Each bit toggles once per occurrence. The two copies of any pair restore it.</summary>
    public int SingleNumber(int[] nums)
    {
        int unique = 0;
        for (int i = 0; i < nums.Length; i++)
        {
            unique ^= nums[i];
        }
        return unique;
    }
}
