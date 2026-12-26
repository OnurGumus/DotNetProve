/// <summary>LeetCode 334. Look for three strictly increasing values in index order.</summary>
public class Solution
{
    /// <summary>Track the lowest ending values for a single entry and an increasing pair.</summary>
    /// <param name="nums">One to 500,000 signed integers. Equal values cannot extend a sequence.</param>
    /// <returns>True when a later value can extend an increasing pair.</returns>
    public bool IncreasingTriplet(int[] nums)
    {
        int smallest = int.MaxValue, middle = int.MaxValue;
        for (int i = 0; i < nums.Length; i++)
        {
            int x = nums[i];
            // A new minimum leaves the earlier pair intact. In [2, 4, 1, 5],
            // the 4 still has its original partner 2 when the 5 arrives.
            if (x <= smallest) smallest = x;
            else if (x <= middle) middle = x;
            else return true;
        }
        return false;
    }
}
