/// <summary>LeetCode 746. Pay for the stair you leave, including the final jump.</summary>
public class Solution
{
    /// <summary>Positions zero and one are free starting points. Reach i from i-1 or i-2.</summary>
    public int MinCostClimbingStairs(int[] cost)
    {
        int a = 0, b = 0;
        for (int i = 2; i <= cost.Length; i++)
        {
            int next = Math.Min(a + cost[i - 2], b + cost[i - 1]);
            a = b;
            b = next;
        }
        return b;
    }
}
