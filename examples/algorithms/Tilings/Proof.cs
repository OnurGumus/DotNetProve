#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>Compare the rolling registers with the unique modular sequence, including widths one and two.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool BoardRecurrence(int n, int[] ways)
    {
        Prove.Assume(1 <= n && n <= 1000);
        Prove.Assume(ways.Length == n + 3 && ways[0] == 1 && ways[1] == 1 && ways[2] == 2);
        Prove.Assume(Contract.ForAll(0, ways.Length, i => 0 <= ways[i] && ways[i] < 1000000007));
        Prove.Assume(Contract.ForAll(3, ways.Length, i => ways[i] == (ways[i - 3] + 2L * ways[i - 1]) % 1000000007L));
        return new Solution().NumTilings(n, ways) == ways[n];
    }
}
#endif
