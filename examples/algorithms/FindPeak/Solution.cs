/// <summary>LeetCode 162. Follow the uphill edge to retain a peak.</summary>
public class Solution
{
    /// <summary>Each retained endpoint exceeds its discarded neighbor, if one exists.</summary>
    public int FindPeakElement(int[] nums)
    {
        int lo = 0, hi = nums.Length - 1;
        while (lo < hi)
        {
#if PROOF
            Prove.Invariant(0 <= lo && lo <= hi && hi < nums.Length);
            Prove.Invariant(lo == 0 || nums[lo - 1] < nums[lo]);
            Prove.Invariant(hi == nums.Length - 1 || nums[hi] > nums[hi + 1]);
            Prove.Decreases(hi - lo);
#endif
            int mid = lo + (hi - lo) / 2;
            if (nums[mid] < nums[mid + 1]) lo = mid + 1;
            else hi = mid;
        }
        return lo;
    }
}
