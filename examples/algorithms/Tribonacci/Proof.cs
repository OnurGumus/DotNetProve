#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>The three starting values and the recurrence uniquely determine every legal answer.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool ThreeTerms(int n, int[] terms)
    {
        Prove.Assume(0 <= n && n <= 37);
        Prove.Assume(terms.Length == 38 && terms[0] == 0 && terms[1] == 1 && terms[2] == 1);
        Prove.Assume(Contract.ForAll(0, 38, i => terms[i] >= 0));
        Prove.Assume(Contract.ForAll(3, 38, i => terms[i] == (long)terms[i - 3] + terms[i - 2] + terms[i - 1]));
        return new Solution().Tribonacci(n, terms) == terms[n];
    }
}
#endif
