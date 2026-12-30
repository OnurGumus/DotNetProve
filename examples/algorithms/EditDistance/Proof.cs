#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    static bool Valid(int value, int diagonal, int left, int above, bool same) =>
        same ? value == diagonal :
            value <= left + 1 && value <= above + 1 && value <= diagonal + 1 &&
            (value == left + 1 || value == above + 1 || value == diagonal + 1);

    /// <summary>Equal characters need no edit. Otherwise pay once for insertion, deletion or replacement.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool CheapestEdit(int diagonal, int left, int above, bool same)
    {
        Prove.Assume(0 <= diagonal && diagonal <= 500);
        Prove.Assume(0 <= left && left <= 500);
        Prove.Assume(0 <= above && above <= 500);
        int value = Solution.Cell(diagonal, left, above, same);
        return Valid(value, diagonal, left, above, same);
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
            Valid(table[k], table[k - 1025], table[k - 1], table[k - 1024],
                a[(k >> 10) - 1] == b[(k & 1023) - 1])));
        return new Solution().MinDistance(a, b) == table[table.Length - 1];
    }
}
#endif
