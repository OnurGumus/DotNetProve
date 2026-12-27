#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>The new row is the sequence of prefix sums of the old row.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool DisjointArrivals(int[] row, int[] expected)
    {
        Prove.Assume(1 <= row.Length && row.Length <= 100 && expected.Length == row.Length);
        Prove.Assume(row != expected && row[0] == 1 && expected[0] == 1);
        Prove.Assume(Contract.ForAll(1, row.Length, i =>
            expected[i] == (long)expected[i - 1] + row[i]));
        Prove.Modifies(row, 1, row.Length);
        Solution.Advance(row, expected, 0);
        return Contract.ForAll(0, row.Length, i => row[i] == expected[i]);
    }

    [Prove, NoThrow, NoOverflow]
    static bool GridPaths(int m, int n, int[] rows)
    {
        Prove.Assume(1 <= m && m <= 100 && 1 <= n && n <= 100 && rows.Length == 128 * (m - 1) + n);
        Prove.Assume(Contract.ForAll(0, n, j => rows[j] == 1));
        Prove.Assume(Contract.ForAll(0, rows.Length, k => (k & 127) != 0 || rows[k] == 1));
        Prove.Assume(Contract.ForAll(0, rows.Length, k =>
            k < 128 || (k & 127) == 0 || (k & 127) >= n || rows[k] == (long)rows[k - 128] + rows[k - 1]));
        return new Solution().UniquePaths(m, n, rows) == rows[128 * (m - 1) + n - 1];
    }
}
#endif
