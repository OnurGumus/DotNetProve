/// <summary>LeetCode 643. Maximize the average of exactly k consecutive entries.</summary>
public class Solution
{
    /// <summary>Compares integer sums and rounds only the winning quotient.</summary>
    /// <param name="nums">One to 100,000 entries from −10,000 to 10,000.</param>
    /// <param name="k">A positive window width no greater than the array length.</param>
    /// <returns>The largest sum of k consecutive entries divided by k as a double.</returns>
    /// <remarks>All windows have the same positive denominator. Comparing sums
    /// avoids rounding during the scan. Start below every possible sum so a
    /// negative window can win even when every entry is negative.</remarks>
    public double FindMaxAverage(int[] nums, int k)
    {
        int sum = 0, best = int.MinValue;
        for (int i = 0; i < nums.Length; i++)
        {
            // Once the window is full, the arriving entry displaces the one k places back.
            int outgoing = i >= k ? nums[i - k] : 0;
            sum += nums[i] - outgoing;
            // A short prefix is not a candidate, even if it beats every full window.
            if (i + 1 >= k && sum > best)
                best = sum;
        }
        return (double)best / k;
    }
}
