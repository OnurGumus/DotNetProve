#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>The optimum at each landing is the cheaper of its two possible last jumps.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool LastJump(int[] cost, int[] best)
    {
        Prove.Assume(2 <= cost.Length && cost.Length <= 1000);
        Prove.Assume(Contract.ForAll(0, cost.Length, i => 0 <= cost[i] && cost[i] <= 999));
        Prove.Assume(best.Length == cost.Length + 1 && best[0] == 0 && best[1] == 0);
        Prove.Assume(Contract.ForAll(0, best.Length, i => 0 <= best[i] && best[i] <= 999000));
        Prove.Assume(Contract.ForAll(2, best.Length, i => best[i] == Math.Min(best[i - 1] + cost[i - 1], best[i - 2] + cost[i - 2])));
        return new Solution().MinCostClimbingStairs(cost) == best[cost.Length];
    }

    [LoopProof("MinCostClimbingStairs")]
    static long MinCostClimbingStairsLoop(int[] cost, int a, int b, int i, int[] best)
    {
        Prove.Invariant(2 <= i && i <= cost.Length + 1);
        Prove.Invariant(a == best[i - 2] && b == best[i - 1]);
        return cost.Length + 1 - i;
    }
}
#endif
