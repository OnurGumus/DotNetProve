/// <summary>LeetCode 724. Find the first index whose two sides have equal sums.</summary>
public class Solution
{
    /// <summary>Move one value at a time from right to left. Test for balance
    /// while the current value belongs to neither side.</summary>
    /// <param name="nums">One to 10,000 integers, each from −1,000 through 1,000.</param>
    /// <returns>The leftmost pivot, or −1 if every index fails the balance test.</returns>
    public int PivotIndex(int[] nums)
    {
        int right = 0;
        for (int i = 0; i < nums.Length; i++)
            right += nums[i];

        int left = 0;
        for (int i = 0; i < nums.Length; i++)
        {
            right -= nums[i];
            if (left == right) return i;
            left += nums[i];
        }
        return -1;
    }
}
