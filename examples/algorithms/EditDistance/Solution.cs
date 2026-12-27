#if PROOF
using System.Diagnostics.Contracts;
#endif

/// <summary>LeetCode 72. Save the diagonal before overwriting a row.</summary>
public class Solution
{
    /// <summary>Equal characters need no edit. Otherwise pay once for insertion, deletion or replacement.</summary>
    internal static int Cell(int diagonal, int left, int above, bool same) =>
        same ? diagonal : 1 + Math.Min(diagonal, Math.Min(left, above));

    /// <summary>Row j starts above the current cell. Row j-1 is already on this row.</summary>
#if PROOF
    public int MinDistance(string a, string b, int[] table)
#else
    public int MinDistance(string a, string b)
#endif
    {
        var row = new int[b.Length + 1];
        for (int j = 0; j < row.Length; j++)
        {
#if PROOF
            Prove.Invariant(0 <= j && j <= row.Length);
            Prove.Invariant(Contract.ForAll(0, j, k => row[k] == k));
            Prove.Modifies(row, 0, row.Length);
            Prove.Decreases(row.Length - j);
#endif
            row[j] = j;
        }
        for (int i = 1; i <= a.Length; i++)
        {
#if PROOF
            Prove.Invariant(1 <= i && i <= a.Length + 1);
            Prove.Invariant(Contract.ForAll(1024 * (i - 1), 1024 * (i - 1) + row.Length,
                k => row[k & 1023] == table[k]));
            Prove.Modifies(row, 0, row.Length);
            Prove.Decreases(a.Length + 1 - i);
#endif
            int diagonal = row[0];
            row[0] = i;
            for (int j = 1; j <= b.Length; j++)
            {
#if PROOF
                Prove.Invariant(1 <= j && j <= row.Length);
                Prove.Invariant(diagonal == table[1024 * (i - 1) + j - 1]);
                Prove.Invariant(Contract.ForAll(1024 * i, 1024 * i + j, k => row[k & 1023] == table[k]));
                Prove.Invariant(Contract.ForAll(1024 * i + j, 1024 * i + row.Length, k => row[k & 1023] == table[k - 1024]));
                Prove.Modifies(row, 1, row.Length);
                Prove.Decreases(row.Length - j);
                Contract.Assert(row[j - 1] == table[1024 * i + j - 1]);
                Contract.Assert(row[j] == table[1024 * (i - 1) + j]);
#endif
                int above = row[j];
                row[j] = Cell(diagonal, row[j - 1], above, a[i - 1] == b[j - 1]);
#if PROOF
                Contract.Assert(row[j] == table[1024 * i + j]);
#endif
                diagonal = above;
            }
        }
        return row[b.Length];
    }
}
