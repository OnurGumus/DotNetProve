#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>Equal characters need no edit. Otherwise pay once for insertion, deletion or replacement.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool CheapestEdit(int diagonal, int left, int above, bool same)
    {
        Prove.Assume(0 <= diagonal && diagonal <= 500);
        Prove.Assume(0 <= left && left <= 500);
        Prove.Assume(0 <= above && above <= 500);
        int value = Solution.Cell(diagonal, left, above, same);
        return same ? value == diagonal :
            value <= left + 1 && value <= above + 1 && value <= diagonal + 1 && (value == left + 1 || value == above + 1 || value == diagonal + 1);
    }

    [Prove, NoThrow, NoOverflow]
    static bool EditDistanceTable(string a, string b, int[] table)
    {
        Prove.Assume(a.Length <= 500 && b.Length <= 500);
        Prove.Assume(table.Length == 1024 * a.Length + b.Length + 1);
        Prove.Assume(Contract.ForAll(0, b.Length + 1, j => table[j] == j));
        Prove.Assume(Contract.ForAll(0, table.Length, k => (k & 1023) != 0 || table[k] == (k >> 10)));
        Prove.Assume(Contract.ForAll(0, table.Length, k =>
            (k & 1023) > b.Length || 0 <= table[k] && table[k] <= 500));
        Prove.Assume(Contract.ForAll(0, table.Length, k =>
            k < 1024 || (k & 1023) == 0 || (k & 1023) > b.Length ||
            table[k] == (a[(k >> 10) - 1] == b[(k & 1023) - 1]
                    ? table[k - 1025]
                    : 1L + Math.Min(table[k - 1025], Math.Min(table[k - 1], table[k - 1024])))));
        return new Solution().MinDistance(a, b) == table[table.Length - 1];
    }

    [LoopProof("MinDistance#1")]
    static long MinDistanceLoop1(int[] row, int j)
    {
        Prove.Invariant(0 <= j && j <= row.Length);
        Prove.Invariant(Contract.ForAll(0, j, k => row[k] == k));
        Prove.Modifies(row, 0, row.Length);
        return row.Length - j;
    }

    [LoopProof("MinDistance#2")]
    static long MinDistanceLoop2(int[] row, string a, int i, int[] table)
    {
        Prove.Invariant(1 <= i && i <= a.Length + 1);
        Prove.Invariant(Contract.ForAll(1024 * (i - 1), 1024 * (i - 1) + row.Length,
            k => row[k & 1023] == table[k]));
        Prove.Modifies(row, 0, row.Length);
        return a.Length + 1 - i;
    }

    [LoopProof("MinDistance#3")]
    static long MinDistanceLoop3(int[] row, int i, int j, int diagonal, int[] table)
    {
        Prove.Invariant(1 <= j && j <= row.Length);
        Prove.Invariant(diagonal == table[1024 * (i - 1) + j - 1]);
        Prove.Invariant(Contract.ForAll(1024 * i, 1024 * i + j, k => row[k & 1023] == table[k]));
        Prove.Invariant(Contract.ForAll(1024 * i + j, 1024 * i + row.Length, k => row[k & 1023] == table[k - 1024]));
        Prove.Invariant(row[j - 1] == table[1024 * i + j - 1]);
        Prove.Invariant(j == row.Length || row[j] == table[1024 * (i - 1) + j]);
        Prove.Modifies(row, 1, row.Length);
        return row.Length - j;
    }
}
#endif
