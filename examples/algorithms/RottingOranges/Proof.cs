#if PROOF
static class Proof
{
    /// <summary>Exactly one fresh cell changes per successful infection and the second attempt fails.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool InfectOnce(int[] row, int c, int i)
    {
        Prove.Assume(0 <= c && c < row.Length && row.Length <= 10);
        Prove.Assume(0 <= i && i < row.Length);
        int old = row[i];
        bool fresh = row[c] == 1;
        bool changed = Solution.Infect(row, c);
        return changed == fresh && row[i] == (i == c && fresh ? 2 : old) && !Solution.Infect(row, c);
    }
}
#endif
