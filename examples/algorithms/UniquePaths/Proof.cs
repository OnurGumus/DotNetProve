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
        Solution.Advance(row, expected);
        return Contract.ForAll(0, row.Length, i => row[i] == expected[i]);
    }
}
#endif
