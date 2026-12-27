#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    [ProofProjection]
    static int FromIntervals(int[] starts, int[] ends, int[] points, int[] groups, int j) =>
        new Solution().FindMinArrowShots(Prove.RowsByEnd(starts, ends, points, groups, j));

    /// <summary>Moving a shot right to the earliest end preserves each later balloon that the original shot hit.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool RightmostShot(int start, int early, int late, int point)
    {
        Prove.Assume(early <= late && point <= early);
        return Solution.Misses(start, early) == (early < start) &&
            (start > point || !Solution.Misses(start, early) && early <= late);
    }

    // Sorted input has one row per original interval, including duplicates.
    [Prove, NoThrow, NoOverflow]
    static bool MinimumShots(int[] starts, int[] ends, int j)
    {
        Prove.Modifies(starts, 0, 0);
        Prove.Modifies(ends, 0, 0);
        int n = starts.Length;
        Prove.Assume(1 <= n && n <= 100000 && ends.Length == n && starts != ends);
        Prove.Assume(Contract.ForAll(0, n, i => starts[i] < ends[i]));
        Prove.Assume(Contract.ForAll(1, n, i => ends[i - 1] <= ends[i]));
        Prove.Assume(0 <= j && j < n);
        var points = new int[n];
        var groups = new int[n];
        int result = FromIntervals(starts, ends, points, groups, j);
        int count = groups[n - 1];
        return 1 <= count && count <= n && result == count &&
            points[0] == ends[0] && groups[0] == 1 &&
            (starts[j] <= points[j] && points[j] <= ends[j]) &&
            (j == 0 ||
                (groups[j] == groups[j - 1] && points[j] == points[j - 1]) ||
                ((long)groups[j] == (long)groups[j - 1] + 1 &&
                    starts[j] > points[j - 1] && points[j] == ends[j]));
    }
}
#endif
