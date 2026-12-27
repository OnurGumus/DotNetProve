/// <summary>LeetCode 162. Follow the uphill edge to retain a peak.</summary>
public class Solution
{
    /// <summary>Each retained endpoint exceeds its discarded neighbor, if one exists.</summary>
    public int FindPeakElement(int[] nums)
    {
        int lo = 0, hi = nums.Length - 1;
        while (lo < hi)
        {
            int mid = lo + (hi - lo) / 2;
            if (nums[mid] < nums[mid + 1]) lo = mid + 1;
            else hi = mid;
        }
        return lo;
    }
}
