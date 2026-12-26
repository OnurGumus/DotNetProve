#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>The zero entry and the quotient and remainder rule uniquely determine the population count of every entry.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool EveryBitCount(int n)
    {
        Prove.Assume(0 <= n && n <= 100000);
        int[] a = new Solution().CountBits(n);
        return a.Length == n + 1 && a[0] == 0 &&
            Contract.ForAll(1, a.Length, i => a[i] == a[i / 2] + i % 2);
    }
}
#endif
