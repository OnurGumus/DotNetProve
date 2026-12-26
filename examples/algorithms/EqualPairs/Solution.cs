/// <summary>LeetCode 2352. Count ordered pairs of a row and an equal column.</summary>
public class Solution
{
    /// <summary>Compare the sequences in order. The first difference rules out this pair.</summary>
    static bool Matches(int[][] grid, int row, int col)
    {
        for (int k = 0; k < grid.Length; k++)
            if (grid[row][k] != grid[k][col]) return false;

        return true;
    }

    /// <summary>Compare every row with every column. Two equal rows and three
    /// matching columns contribute six pairs because their positions differ.</summary>
    /// <param name="grid">A square of side 1 through 200.</param>
    public int EqualPairs(int[][] grid)
    {
        int n = grid.Length;
        int pairs = 0;
        for (int row = 0; row < n; row++)
            for (int col = 0; col < n; col++)
                if (Matches(grid, row, col)) pairs++;

        return pairs;
    }
}
