#if PROOF
static class Proof
{
    /// <summary>A noninitial cell qualifies exactly when a cardinal neighbor lies outside the grid.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool BoundaryAfterMove(int r, int c, int rows, int cols, int d)
    {
        Prove.Assume(0 <= r && r < rows && rows <= 100);
        Prove.Assume(0 <= c && c < cols && cols <= 100);
        Prove.Assume(0 <= d && d <= 9999);
        return Solution.Exit(r, c, rows, cols, d) == (d != 0 &&
            (r - 1 < 0 || r + 1 >= rows || c - 1 < 0 || c + 1 >= cols));
    }
}
#endif
