/// <summary>LeetCode 1004. Find the longest interval containing at most k zeroes.</summary>
public class Solution
{
    /// <summary>Grows the record length by one when possible. Otherwise slides it right by one.</summary>
    /// <param name="nums">One to 100,000 binary digits.</param>
    /// <param name="k">The number of zeroes we may flip, from zero through the input length.</param>
    /// <returns>The longest run obtainable with at most k flips.</returns>
    public int LongestOnes(int[] nums, int k)
    {
        int left = 0, zeroes = 0;
        for (int right = 0; right < nums.Length; right++)
        {
            if (nums[right] == 0) zeroes++;
            if (zeroes > k)
            {
                // Sliding keeps the record width, even if this window costs too much.
                if (nums[left] == 0) zeroes--;
                left++;
            }
        }
        return nums.Length - left;
    }
}
