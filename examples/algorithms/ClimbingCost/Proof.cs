#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    // A cheapest arrival beats or ties both legal jumps and pays for one of them.
    static bool Cheapest(int paid, int one, int two) =>
        paid <= one && paid <= two && (paid == one || paid == two);

    [Prove, NoThrow, NoOverflow]
    static bool LastJump(int[] cost, int[] best, bool[] paid)
    {
        Prove.Assume(Prove.LengthBetween(cost, 2, 1000));
        Prove.Assume(Prove.AllBetween(cost, 0, 999));
        Prove.Assume(best.Length == cost.Length + 1 && best[0] == 0 && best[1] == 0);
        Prove.Assume(Prove.AllBetween(best, 0, 999000));
        Prove.Assume(Contract.ForAll(2, best.Length, i =>
            Cheapest(best[i], best[i - 1] + cost[i - 1], best[i - 2] + cost[i - 2])));
        // A legal path can skip one stair, never two in a row.
        Prove.Assume(paid.Length == cost.Length);
        Prove.Assume(Contract.ForAll(1, paid.Length, i => paid[i - 1] || paid[i]));
        Prove.ReadOnly(cost);
        int answer = new Solution().MinCostClimbingStairs(cost);
        Contract.Assert(answer == best[cost.Length]);

        int total = 0;
        for (int i = 0; i < cost.Length; i++)
        {
            Prove.Invariant(0 <= total && total <= 999 * i);
            Prove.Invariant(best[i] <= total);
            Prove.Invariant(i == cost.Length || i == 0 || !paid[i - 1] || best[i + 1] <= total);
            if (paid[i]) total += cost[i];
        }
        return answer <= total;
    }
}
#endif
