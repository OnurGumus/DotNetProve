/// <summary>LeetCode 11. Find two lines that hold the most water.</summary>
public class Solution
{
    /// <summary>Discards the shorter wall after checking its widest remaining container.</summary>
    /// <param name="height">Two to 100,000 heights, each between zero and 10,000.</param>
    /// <returns>The largest width times the shorter of the two heights.</returns>
    /// <remarks>Moving the taller wall inward would reduce the width while the shorter
    /// wall still limits depth. On a tie either wall can go. Each step removes one
    /// wall, giving linear time and constant extra space.</remarks>
    public int MaxArea(int[] height)
    {
        int left = 0, right = height.Length - 1;
        int best = 0;
        while (left < right)
        {
            int area = (right - left) * Math.Min(height[left], height[right]);
            if (area > best) best = area;

            if (height[left] <= height[right]) left++;
            else right--;
        }
        return best;
    }
}
