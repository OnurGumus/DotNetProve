#if PROOF

static class Proof
{
    /// <summary>The three starting values and the recurrence uniquely determine every legal answer.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool ThreeTerms(int n)
    {
        Prove.Assume(0 <= n && n <= 37);
        var terms = new long[38];
        terms[1] = terms[2] = 1;
        for (int i = 3; i < terms.Length; i++)
            terms[i] = terms[i - 3] + terms[i - 2] + terms[i - 1];
        return new Solution().Tribonacci(n) == terms[n];
    }
}
#endif
