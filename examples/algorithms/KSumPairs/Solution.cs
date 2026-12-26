/// <summary>LeetCode 1679. Count disjoint pairs whose sum is k.</summary>
public class Solution
{
    /// <summary>Match each number with a waiting occurrence of its only possible partner.</summary>
    /// <param name="nums">One to 100,000 values between one and one billion.</param>
    /// <param name="k">A target between one and one billion.</param>
    /// <returns>The maximum number of pairs that use each index at most once.</returns>
    /// <remarks>A waiting partner can always be used now. Saving it for later
    /// could only match it with another copy of the same value.</remarks>
    public int MaxOperations(int[] nums, int k)
    {
        var waiting = new Dictionary<int, int>();
        int pairs = 0;
        for (int i = 0; i < nums.Length; i++)
        {
            int value = nums[i], partner = k - value;
            // Look up the partner before saving this occurrence. Even when
            // value equals partner, the two indices must be different.
            if (waiting.TryGetValue(partner, out int available) && available > 0)
            {
                waiting[partner] = available - 1;
                pairs++;
            }
            else
            {
                waiting.TryGetValue(value, out int copies);
                waiting[value] = copies + 1;
            }
        }
        return pairs;
    }
}
