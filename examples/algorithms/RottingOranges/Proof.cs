#if PROOF
static class Proof
{
    [Prove, NoThrow, NoOverflow]
    static bool InfectionTime(int[][] grid)
    {
        Prove.Assume(Prove.SourceGrid(grid, 10, 10));
        return Prove.CoverTime(grid) == new Solution().OrangesRotting(grid);
    }
}
#endif
