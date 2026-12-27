#if PROOF
using System.Linq;

static class Proof
{
    /// <summary>A replacement beats every earlier contender, and a tie preserves the first winner.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool EarliestPeak(int sum, int best, int earlier)
    {
        Prove.Assume(earlier <= best);
        return (Solution.Better(sum, best) == false || sum > earlier) &&
            (Solution.Better(sum, best) || best >= sum) &&
            (best != sum || Solution.Better(sum, best) == false);
    }

    /// <summary>The running total is exact even at the largest level with all values of the same sign.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool LevelTotal(int taken, int sum, int value)
    {
        Prove.Assume(0 <= taken && taken < 10000);
        Prove.Assume(-100000 * taken <= sum && sum <= 100000 * taken);
        Prove.Assume(-100000 <= value && value <= 100000);
        int next = Solution.Accumulate(sum, value);
        return next == (long)sum + (long)value && next > -2147483648 &&
            -100000 * (taken + 1) <= next && next <= 100000 * (taken + 1);
    }

    /// <summary>Initialize from the first real level and retain the earliest one-based index at each tie.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool WinnerIndex(int level, int answer, int best, int sum)
    {
        Prove.Assume(1 <= level && level <= 10000 && 0 <= answer && answer < level);
        Prove.Assume(-1000000000 <= sum && sum <= 1000000000);
        Prove.Assume((level == 1 && best == -2147483648) || (level > 1 && answer >= 1));
        bool replace = Solution.Better(sum, best);
        int winner = (replace ? level : answer);
        return 1 <= winner && winner <= level &&
            (winner == level) == (level == 1 || sum > best) &&
            (sum != best || winner == answer);
    }

    [Prove, NoThrow, NoOverflow]
    static bool FirstHighestTotal(TreeNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(TreeNode.left), nameof(TreeNode.right)));
        var levels = Prove.TreeLevels(root, nameof(TreeNode.val));
        Prove.Assume(levels.Length > 0);
        Prove.Assume(levels.Sum(row => (long)row.Length) <= 10000);
        Prove.Assume(levels.Min(row => row.Min()) >= -100000);
        Prove.Assume(levels.Max(row => row.Max()) <= 100000);
        var sums = levels.Select(row => row.Sum()).ToArray();
        return new Solution().MaxLevelSum(root!) == Array.IndexOf(sums, sums.Max()) + 1;
    }
}
#endif
