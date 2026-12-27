#if PROOF
static class Proof
{
    /// <summary>Replacing a retained interval by an earlier finish preserves every possible next choice.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool EarlierFinish(int start, int early, int late)
    {
        Prove.Assume(early <= late);
        return Solution.Compatible(start, early) == (early <= start) && (!Solution.Compatible(start, late) || Solution.Compatible(start, early));
    }

    [Prove, NoThrow, NoOverflow]
    static bool FewestRemovals(int[][] ranges)
    {
        Prove.Assume(Prove.Intervals(ranges, 100000));
        return Prove.PackingAndCover(ranges, IntervalBounds.OpenClosed,
            ranges.Length - new Solution().EraseOverlapIntervals(ranges));
    }
}
#endif
