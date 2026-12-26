#if PROOF
static class Proof
{
    /// <summary>Land cells belong to the same island when a path of shared sides connects them.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool CountsComponents(char[][] grid)
    {
        Prove.Assume(Prove.BinaryGrid(grid, 300, 300));
        int expected = Prove.ComponentCount(Prove.Cells(grid, '1'), Adjacency.Orthogonal);
        return new Solution().NumIslands(grid) == expected;
    }
}
#endif
