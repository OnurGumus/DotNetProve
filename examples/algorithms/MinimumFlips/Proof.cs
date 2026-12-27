#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>A concrete repair attains the reported cost and no other legal pair of replacement bits is cheaper.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool CheapestRepair(int a, int b, int c, int x, int y)
    {
        Prove.Assume(0 <= a && a <= 1 && 0 <= b && b <= 1 && 0 <= c && c <= 1);
        Prove.Assume(0 <= x && x <= 1 && 0 <= y && y <= 1);
        int cost = Solution.Repair(a, b, c);
        int keepA = a & c, adjustB = (keepA == 0 ? c : b & c);
        return (keepA | adjustB) == c && cost == (a ^ keepA) + (b ^ adjustB) &&
            ((x | y) != c || cost <= (a ^ x) + (b ^ y));
    }

    /// <summary>Every mismatching column needs one flip. Clearing two ones needs one more.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool AllColumns(int a, int b, int c, int[] costs)
    {
        Prove.Assume(1 <= a && a <= 1000000000 && 1 <= b && b <= 1000000000 && 1 <= c && c <= 1000000000);
        int mismatch = (a | b) ^ c;
        int twice = a & b & ~c;
        Prove.Assume(costs.Length == 31 && costs[0] == 0);
        Prove.Assume(Contract.ForAll(0, 31, i => 0 <= costs[i] && costs[i] <= 2 * i));
        Prove.Assume(Contract.ForAll(0, 30, i =>
            costs[i + 1] == (long)costs[i] + ((mismatch >> i) & 1) + ((twice >> i) & 1)));
        return new Solution().MinFlips(a, b, c) == costs[30];
    }

    [LoopProof("MinFlips")]
    static long MinFlipsLoop(int flips, int i, int[] costs)
    {
        Prove.Invariant(0 <= i && i <= 30);
        Prove.Invariant(flips == costs[i]);
        return 30 - i;
    }
}
#endif
