#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>Moving a shot right to the earliest end preserves each later balloon that the original shot hit.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool RightmostShot(int start, int early, int late, int point)
    {
        Prove.Assume(early <= late && point <= early);
        return Solution.Misses(start, early) == (early < start) &&
            (start > point || !Solution.Misses(start, early) && early <= late);
    }

    // Sorted input has one row per original interval, including duplicates.
    [Prove, SeparateInputs, NoThrow, NoOverflow]
    static bool MinimumShots(int[] starts, int[] ends, int j, int[] points, long[] groups)
    {
        Prove.Modifies(starts, 0, 0);
        Prove.Modifies(ends, 0, 0);
        int n = starts.Length;
        Prove.Assume(1 <= n && n <= 100000 && ends.Length == n);
        Prove.Assume(Contract.ForAll(0, n, i => starts[i] < ends[i]));
        Prove.Assume(Contract.ForAll(1, n, i => ends[i - 1] <= ends[i]));
        Prove.Assume(0 <= j && j < n);
        // The first endpoint and this recurrence uniquely define a trace for every input.
        Prove.Assume(points.Length == n && groups.Length == n);
        Prove.Assume(Contract.ForAll(0, n, i => 1 <= groups[i] && groups[i] <= n));
        Prove.Assume(points[0] == ends[0] && groups[0] == 1);
        Prove.Assume(Contract.ForAll(1, n, i => starts[i] > points[i - 1]
            ? points[i] == ends[i] && groups[i] == groups[i - 1] + 1
            : points[i] == points[i - 1] && groups[i] == groups[i - 1]));
        int result = Solution.Scan(starts, ends);
        long count = groups[n - 1];
        return 1 <= count && count <= n && result == count &&
            points[0] == ends[0] && groups[0] == 1 &&
            (starts[j] <= points[j] && points[j] <= ends[j]) &&
            (j == 0 ||
                (groups[j] == groups[j - 1] && points[j] == points[j - 1]) ||
                (groups[j] == groups[j - 1] + 1 &&
                    starts[j] > points[j - 1] && points[j] == ends[j]));
    }

    [LoopProof("Scan")]
    static long ScanLoop(int[] starts, int[] ends, int i, int count, int end, int j, int[] points, long[] groups)
    {
        Prove.Invariant(1 <= i && i <= starts.Length && 1 <= count && count <= i);
        Prove.Invariant(points[0] == ends[0] && groups[0] == 1);
        Prove.Invariant(points[i - 1] == end && groups[i - 1] == count && end <= ends[i - 1]);
        Prove.Invariant(j >= i || starts[j] <= points[j] && points[j] <= ends[j]);
        Prove.Invariant(j == 0 || j >= i ||
            (groups[j] == groups[j - 1] && points[j] == points[j - 1]) ||
            (groups[j] == groups[j - 1] + 1 &&
                starts[j] > points[j - 1] && points[j] == ends[j]));
        return starts.Length - i;
    }
}
#endif
