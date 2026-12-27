#if PROOF
using System.Diagnostics.Contracts;
#endif

/// <summary>LeetCode 62. Paths enter a cell from above or from the left.</summary>
public class Solution
{
    /// <summary>At j the old entry is the number arriving from above.
    /// Its left neighbor already belongs to this row. The first column stays one.</summary>
#if PROOF
    internal static void Advance(int[] row, int[] expected, int offset)
#else
    internal static void Advance(int[] row)
#endif
    {
        for (int j = 1; j < row.Length; j++)
        {
#if PROOF
            Prove.Invariant(1 <= j && j <= row.Length);
            Prove.Invariant(Contract.ForAll(offset, offset + j, k => row[k & 127] == expected[k]));
            Prove.Invariant(Contract.ForAll(offset + j, offset + row.Length, k =>
                (offset == 0 || row[k & 127] == expected[k - 128]) &&
                expected[k] == (long)expected[k - 1] + row[k & 127]));
            Prove.Modifies(row, 1, row.Length);
            Prove.Decreases(row.Length - j);
            Contract.Assert(row[j - 1] == expected[offset + j - 1]);
            Contract.Assert((long)row[j] + row[j - 1] == expected[offset + j]);
#endif
            row[j] += row[j - 1];
        }
    }

    /// <summary>Only right moves reach the first row. Each sweep adds one down move.</summary>
#if PROOF
    // Each sweep can be checked against its own reference row.
    public int UniquePaths(int m, int n, int[] rows)
#else
    public int UniquePaths(int m, int n)
#endif
    {
        var paths = new int[n];
        for (int k = 0; k < n; k++)
        {
#if PROOF
            Prove.Invariant(0 <= k && k <= n);
            Prove.Invariant(Contract.ForAll(0, k, j => paths[j] == 1));
            Prove.Modifies(paths, 0, n);
            Prove.Decreases(n - k);
#endif
            paths[k] = 1;
        }
        for (int i = 1; i < m; i++)
        {
#if PROOF
            Prove.Invariant(1 <= i && i <= m);
            Prove.Invariant(Contract.ForAll(128 * (i - 1), 128 * (i - 1) + n, k => paths[k & 127] == rows[k]));
            Prove.Modifies(paths, 1, n);
            Prove.Decreases(m - i);
            Advance(paths, rows, 128 * i);
#else
            Advance(paths);
#endif
        }
        return paths[n - 1];
    }
}
