#if PROOF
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
}
#endif
