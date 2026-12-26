#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>A row and column agree when their entries match at every offset.</summary>
    static bool Equal(int[][] grid, int row, int col) =>
        Contract.ForAll(0, grid.Length, k => grid[row][k] == grid[k][col]);

    /// <summary>Sum one contribution per ordered pair. Equal rows at different
    /// positions each contribute, even when they share the same array.</summary>
    static int Expected(int[][] grid)
    {
        int count = 0;
        for (int row = 0; row < grid.Length; row++)
            for (int col = 0; col < grid.Length; col++)
                count += Equal(grid, row, col) ? 1 : 0;
        return count;
    }

    /// <summary>Check the early-exit scan against the definition of equality.</summary>
    /// <param name="grid">A square of side 1 through 200. Only equality matters,
    /// so the proof allows every signed integer in each cell.</param>
    [Prove, NoThrow, NoOverflow]
    static bool CountsExactlyEqualPairs(int[][] grid)
    {
        Prove.Assume(1 <= grid.Length && grid.Length <= 200);
        Prove.Assume(Contract.ForAll(0, grid.Length, r => grid[r] != null && grid[r].Length == grid.Length));
        int expected = Expected(grid);
        return new Solution().EqualPairs(grid) == expected;
    }
}
#endif
