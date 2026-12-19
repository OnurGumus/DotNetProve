#if PROOF
static class Proof
{
    [Prove, NoThrow, NoOverflow]
    static bool CountsComponents(char[][] grid)
    {
        Prove.Assume(Prove.BinaryGrid(grid, 300, 300));
        int expected = Prove.Components4(grid, '1');
        return new Solution().NumIslands(grid) == expected;
    }
}
#endif
