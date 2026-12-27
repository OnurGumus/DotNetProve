#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    [Prove, NoThrow, NoOverflow]
    static bool GridPaths(int m, int n, int[] rows)
    {
        Prove.Assume(1 <= m && m <= 100 && 1 <= n && n <= 100 && rows.Length == 128 * (m - 1) + n);
        Prove.Assume(Contract.ForAll(0, n, j => rows[j] == 1));
        Prove.Assume(Contract.ForAll(0, rows.Length, k => (k & 127) != 0 || rows[k] == 1));
        Prove.Assume(Contract.ForAll(0, rows.Length, k =>
            k < 128 || (k & 127) == 0 || (k & 127) >= n || rows[k] == (long)rows[k - 128] + rows[k - 1]));
        return new Solution().UniquePaths(m, n) == rows[128 * (m - 1) + n - 1];
    }

    [LoopProof("UniquePaths#3")]
    static long UniquePathsLoop3(int[] paths, int j, int[] rows, int i)
    {
        Prove.Invariant(1 <= j && j <= paths.Length);
        Prove.Invariant(Contract.ForAll(128 * i, 128 * i + j, k => paths[k & 127] == rows[k]));
        Prove.Invariant(Contract.ForAll(128 * i + j, 128 * i + paths.Length, k =>
            paths[k & 127] == rows[k - 128] &&
            rows[k] == (long)rows[k - 1] + paths[k & 127]));
        Prove.Invariant(paths[j - 1] == rows[128 * i + j - 1]);
        Prove.Invariant(j == paths.Length || (long)paths[j] + paths[j - 1] == rows[128 * i + j]);
        Prove.Modifies(paths, 1, paths.Length);
        return paths.Length - j;
    }

    [LoopProof("UniquePaths#1")]
    static long UniquePathsLoop1(int[] paths, int n, int k)
    {
        Prove.Invariant(0 <= k && k <= n);
        Prove.Invariant(Contract.ForAll(0, k, j => paths[j] == 1));
        Prove.Modifies(paths, 0, n);
        return n - k;
    }

    [LoopProof("UniquePaths#2")]
    static long UniquePathsLoop2(int[] paths, int n, int m, int i, int[] rows)
    {
        Prove.Invariant(1 <= i && i <= m);
        Prove.Invariant(Contract.ForAll(128 * (i - 1), 128 * (i - 1) + n, k => paths[k & 127] == rows[k]));
        Prove.Modifies(paths, 1, n);
        return m - i;
    }
}
#endif
