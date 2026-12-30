#if PROOF

static class Proof
{
    /// <summary>The three starting values and the recurrence uniquely determine every legal answer.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool ThreeTerms(int n)
    {
        Prove.Assume(0 <= n && n <= 37);
        var solution = new Solution();
        int value = solution.Tribonacci(n);
        if (n == 0) return value == 0;
        if (n <= 2) return value == 1;
        return value == (long)solution.Tribonacci(n - 1) +
            solution.Tribonacci(n - 2) + solution.Tribonacci(n - 3);
    }
}
#endif
