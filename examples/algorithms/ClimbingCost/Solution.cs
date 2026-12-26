/// <summary>LeetCode 746. Pay for the stair you leave, including the final jump.</summary>
public class Solution
{
    /// <summary>Positions zero and one are free starting points. Reach i from i-1 or i-2.</summary>
#if PROOF
    // The proof observes a complete table, while the implementation stores just two costs.
    public int MinCostClimbingStairs(int[] cost, int[] best)
#else
    public int MinCostClimbingStairs(int[] cost)
#endif
    {
        int a = 0, b = 0;
        for (int i = 2; i <= cost.Length; i++)
        {
#if PROOF
            Prove.Invariant(2 <= i && i <= cost.Length + 1);
            Prove.Invariant(a == best[i - 2] && b == best[i - 1]);
            Prove.Decreases(cost.Length + 1 - i);
#endif
            int next = Math.Min(a + cost[i - 2], b + cost[i - 1]);
            a = b;
            b = next;
        }
        return b;
    }
}
