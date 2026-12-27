#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>Match equal last characters. Otherwise discard one endpoint and keep the longer subsequence.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool BestSubsequence(int diagonal, int left, int above, bool same)
    {
        Prove.Assume(0 <= diagonal && diagonal <= 1000);
        Prove.Assume(0 <= left && left <= 1000);
        Prove.Assume(0 <= above && above <= 1000);
        int value = Solution.Cell(diagonal, left, above, same);
        return same ? value == diagonal + 1 :
            value >= left && value >= above && (value == left || value == above);
    }

    [Prove, NoThrow, NoOverflow]
    static bool LongestSubsequenceTable(string a, string b, int[] table)
    {
        Prove.Assume(a.Length <= 1000 && b.Length <= 1000);
        Prove.Assume(table.Length == 1024 * a.Length + b.Length + 1);
        Prove.Assume(Contract.ForAll(0, b.Length + 1, j => table[j] == 0));
        Prove.Assume(Contract.ForAll(0, table.Length, k => (k & 1023) != 0 || table[k] == 0));
        Prove.Assume(Contract.ForAll(0, table.Length, k =>
            (k & 1023) > b.Length || 0 <= table[k] && table[k] <= 1000));
        Prove.Assume(Contract.ForAll(0, table.Length, k =>
            k < 1024 || (k & 1023) == 0 || (k & 1023) > b.Length ||
            table[k] == (a[(k >> 10) - 1] == b[(k & 1023) - 1]
                    ? 1L + table[k - 1025]
                    : Math.Max(table[k - 1], table[k - 1024]))));
        return new Solution().LongestCommonSubsequence(a, b) == table[table.Length - 1];
    }

    [LoopProof("LongestCommonSubsequence#1")]
    static long LongestCommonSubsequenceLoop1(int[] row, string a, int i, int[] table)
    {
        Prove.Invariant(1 <= i && i <= a.Length + 1);
        Prove.Invariant(Contract.ForAll(1024 * (i - 1), 1024 * (i - 1) + row.Length,
            k => row[k & 1023] == table[k]));
        Prove.Modifies(row, 0, row.Length);
        return a.Length + 1 - i;
    }

    [LoopProof("LongestCommonSubsequence#2")]
    static long LongestCommonSubsequenceLoop2(int[] row, int i, int j, int diagonal, int[] table)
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
