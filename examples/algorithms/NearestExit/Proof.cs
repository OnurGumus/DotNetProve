#if PROOF
using System.Linq;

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

    /// <summary>The new tail preserves FIFO distance order and attains the shortest possible unseen path.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool ShortestLayer(int layer, int tail, int predecessor)
    {
        Prove.Assume(0 <= layer && layer < 10000);
        Prove.Assume(layer <= tail && tail - layer <= 1);
        Prove.Assume(layer <= predecessor && predecessor < 10000);
        int time = Solution.Arrival(layer);
        return tail <= time && time - layer == 1 && time <= predecessor + 1 &&
            (predecessor != layer || time == predecessor + 1);
    }

    /// <summary>Reject walls, off-grid moves and repeat discoveries without changing any other mark.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool OpenOnce(char[] row, bool[] seen, int column, int index)
    {
        Prove.Assume(0 <= index && index < row.Length && row.Length <= 100);
        Prove.Assume(seen.Length == row.Length);
        bool old = seen[index];
        bool openCell = column >= 0 && column < row.Length && row[column] == '.' && !seen[column];
        bool added = Solution.Mark(row, seen, column);
        return added == openCell && (index != column || !added || seen[index]) &&
            (index == column && added || seen[index] == old) && !Solution.Mark(row, seen, column);
    }

    [Prove, NoThrow, NoOverflow]
    static bool MinimumDistance(char[][] maze, int[] entrance)
    {
        Prove.Assume(Prove.Rectangular(maze, 100, 100));
        Prove.Assume(Prove.IsCell(maze, entrance, '.'));
        var distances = Prove.Distances(Prove.Cell(maze, entrance), Prove.Cells(maze, '.'),
            Prove.Boundary(maze), Adjacency.Orthogonal);
        int expected = distances.Where(d => d > 0).DefaultIfEmpty(-1).Min();
        return new Solution().NearestExit(maze, entrance) == expected;
    }
}
#endif
