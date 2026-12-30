#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    static bool Valid(int value, int diagonal, int left, int above, bool same) =>
        same ? value == diagonal + 1 :
            value >= left && value >= above && (value == left || value == above);

    /// <summary>Match equal last characters. Otherwise discard one endpoint and keep the longer subsequence.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool BestSubsequence(int diagonal, int left, int above, bool same)
    {
        Prove.Assume(0 <= diagonal && diagonal <= 1000);
        Prove.Assume(0 <= left && left <= 1000);
        Prove.Assume(0 <= above && above <= 1000);
        int value = Solution.Cell(diagonal, left, above, same);
        return Valid(value, diagonal, left, above, same);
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
            Valid(table[k], table[k - 1025], table[k - 1], table[k - 1024],
                a[(k >> 10) - 1] == b[(k & 1023) - 1])));
        return new Solution().LongestCommonSubsequence(a, b) == table[table.Length - 1];
    }
}
#endif
