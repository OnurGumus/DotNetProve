#if PROOF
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
}
#endif
