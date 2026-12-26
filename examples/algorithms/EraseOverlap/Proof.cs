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
}
#endif
