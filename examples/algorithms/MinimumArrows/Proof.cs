#if PROOF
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

    [Prove, NoThrow, NoOverflow]
    static bool MinimumShots(int[][] ranges)
    {
        Prove.Assume(Prove.Intervals(ranges, 100000));
        return Prove.PackingAndCover(ranges, IntervalBounds.Closed,
            new Solution().FindMinArrowShots(ranges));
    }
}
#endif
