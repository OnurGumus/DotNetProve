#if PROOF
static class Proof
{
    /// <summary>Every legal hidden number is found, even when the upper bound is Int32.MaxValue.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool FindsHiddenNumber(int n, int pick)
    {
        Prove.Assume(1 <= pick && pick <= n);
        var game = new Solution { Pick = pick };
        return game.GuessNumber(n) == pick && game.Pick == pick;
    }

    [LoopProof("GuessNumber")]
    static long GuessNumberLoop(int n, int lo, int hi, int pick)
    {
        Prove.Invariant(1 <= lo && lo <= pick && pick <= hi && hi <= n);
        return hi - lo;
    }
}
#endif
