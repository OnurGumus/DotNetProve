#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>The optimum at each landing is the cheaper of its two possible last jumps.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool LastJump(int[] cost, int[] best)
    {
        Prove.Assume(Prove.LengthBetween(cost, 2, 1000));
        Prove.Assume(Prove.AllBetween(cost, 0, 999));
        Prove.Assume(best.Length == cost.Length + 1 && best[0] == 0 && best[1] == 0);
        Prove.Assume(Prove.AllBetween(best, 0, 999000));
        Prove.Assume(Contract.ForAll(2, best.Length, i => best[i] == Math.Min(best[i - 1] + cost[i - 1], best[i - 2] + cost[i - 2])));
        return new Solution().MinCostClimbingStairs(cost) == best[cost.Length];
    }
}
#endif
