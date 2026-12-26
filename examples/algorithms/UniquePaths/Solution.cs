#if PROOF
using System.Diagnostics.Contracts;
#endif

/// <summary>LeetCode 62. Paths enter a cell from above or from the left.</summary>
public class Solution
{
    /// <summary>At j the old entry is the number arriving from above.
    /// Its left neighbor already belongs to this row. The first column stays one.</summary>
#if PROOF
    internal static void Advance(int[] row, int[] expected)
#else
    internal static void Advance(int[] row)
#endif
    {
        for (int j = 1; j < row.Length; j++)
        {
#if PROOF
            Prove.Invariant(1 <= j && j <= row.Length);
            Prove.Invariant(Contract.ForAll(0, j, k => row[k] == expected[k]));
            Prove.Invariant(Contract.ForAll(j, row.Length, k =>
                expected[k] == (long)expected[k - 1] + row[k]));
            Prove.Modifies(row, 1, row.Length);
            Prove.Decreases(row.Length - j);
#endif
            row[j] += row[j - 1];
        }
    }

    /// <summary>Only right moves reach the first row. Each sweep adds one down move.</summary>
#if PROOF
    // Each sweep can be checked against its own reference row.
    public int UniquePaths(int m, int n, int[][] rows)
#else
    public int UniquePaths(int m, int n)
#endif
    {
        int[] paths = Enumerable.Repeat(1, n).ToArray();
        for (int i = 1; i < m; i++)
#if PROOF
            Advance(paths, rows[i]);
#else
            Advance(paths);
#endif
        return paths[n - 1];
    }
}
