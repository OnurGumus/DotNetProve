/// <summary>LeetCode 198. Find the largest total from nonadjacent houses.</summary>
public class Solution
{
    /// <summary>Computes the best payout in one pass, leaving the amounts unchanged.</summary>
    /// <param name="nums">One to 100 houses in street order, each worth 0 to 400.</param>
    /// <returns>The maximum sum achievable without taking neighboring houses.</returns>
    /// <remarks>Before each house, <c>best</c> covers the houses already
    /// visited. <c>previous</c> covers that prefix without its last house.
    /// Keeping just these two totals makes the extra space constant.</remarks>
    public int Rob(int[] nums)
    {
        int previous = 0, best = 0;
        for (int i = 0; i < nums.Length; i++)
        {
            // Skipping i keeps best. Taking i rules out i - 1, so add
            // its value to the best total from before that neighbor.
            int next = Math.Max(best, previous + nums[i]);
            previous = best;
            best = next;
        }
        return best;
    }
}
