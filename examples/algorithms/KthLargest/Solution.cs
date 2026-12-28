/// <summary>LeetCode 215. Binary search the answer by counting how many entries clear each threshold.</summary>
public class Solution
{
    /// <summary>Keep duplicates. Each occurrence occupies its own rank.</summary>
    internal static int Above(int[] nums, int limit)
    {
        int count = 0;
        for (int i = 0; i < nums.Length; i++)
            if (nums[i] > limit) count++;
        return count;
    }

    /// <summary>At least k values reach low, but fewer than k reach high.</summary>
    public int FindKthLargest(int[] nums, int k)
    {
        checked
        {
            int low = -10000, high = 10001;
            while (high - low > 1)
            {
                int mid = low + (high - low) / 2;
                if (Above(nums, mid - 1) >= k) low = mid;
                else high = mid;
            }
            return low;
        }
    }
}
