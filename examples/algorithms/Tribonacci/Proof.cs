#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>The three starting values and the recurrence uniquely determine every legal answer.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool ThreeTerms(int n, int[] terms)
    {
        Prove.Assume(0 <= n && n <= 37);
        Prove.Assume(3 <= terms.Length && n < terms.Length && terms.Length <= 38 && terms[0] == 0 && terms[1] == 1 && terms[2] == 1);
        Prove.Assume(Contract.ForAll(0, terms.Length, i => terms[i] >= 0));
        Prove.Assume(Contract.ForAll(3, terms.Length, i => terms[i] == (long)terms[i - 3] + terms[i - 2] + terms[i - 1]));
        return new Solution().Tribonacci(n) == terms[n];
    }

    [LoopProof("Tribonacci")]
    static long TribonacciLoop(int n, int a, int b, int c, int i, int[] terms)
    {
        Prove.Invariant(3 <= i && i <= n + 1);
        Prove.Invariant(a == terms[i - 3] && b == terms[i - 2] && c == terms[i - 1]);
        return n + 1 - i;
    }
}
#endif
