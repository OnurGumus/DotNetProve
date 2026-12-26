/// <summary>LeetCode 1493. Delete exactly one element to obtain the longest run of ones.</summary>
public class Solution
{
    /// <summary>Remembers the last zero. A new zero pushes the left edge past the old one.</summary>
    /// <param name="nums">One to 100,000 binary digits.</param>
    /// <returns>The longest run left after deleting exactly one entry, even on all ones.</returns>
    public int LongestSubarray(int[] nums)
    {
        int left = 0, previous = -1, best = 0;
        for (int right = 0; right < nums.Length; right++)
        {
            if (nums[right] == 0)
            {
                left = previous + 1;
                previous = right;
            }
            // The interval contains right - left + 1 items. Exactly one must go.
            if (right - left >= best) best = right - left;
        }
        return best;
    }
}
