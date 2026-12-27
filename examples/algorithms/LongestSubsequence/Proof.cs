#if PROOF
static class Proof
{
    /// <summary>Match equal last characters. Otherwise discard one endpoint and keep the longer subsequence.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool BestSubsequence(int diagonal, int left, int above, bool same)
    {
        Prove.Assume(0 <= diagonal && diagonal <= 1000);
        Prove.Assume(0 <= left && left <= 1000);
        Prove.Assume(0 <= above && above <= 1000);
        int value = Solution.Cell(diagonal, left, above, same);
        return same ? value == diagonal + 1 :
            value >= left && value >= above && (value == left || value == above);
    }
}
#endif
