using System.Diagnostics.Contracts;
using System.Collections.Generic;

public static class GridTraversal
{
    static bool Positive(int[][] grid, int row, int col) => grid[row][col] > 0;

    static int SumPositive(int[][] grid)
    {
        int total = 0;
        for (int r = 0; r < grid.Length; r++)
            for (int c = 0; c < grid.Length; c++)
                total += Positive(grid, r, c) ? 1 : 0;
        return total;
    }

    static int CountPositive(int[][] grid, int step)
    {
        int count = 0;
        for (int r = 0; r < grid.Length; r++)
            for (int c = 0; c < grid.Length; c++)
                if (grid[r][c] > 0) count += step;
        return count;
    }

    [Prove, NoThrow, NoOverflow]
    static bool CountsPositiveCells(int[][] grid)
    {
        Prove.Assume(1 <= grid.Length && grid.Length <= 200);
        Prove.Assume(Contract.ForAll(0, grid.Length, r => grid[r] != null && grid[r].Length == grid.Length));
        int expected = SumPositive(grid);
        return CountPositive(grid, 1) == expected;
    }

    [ProveFails("returns false")]
    static bool CountsTwice(int[][] grid)
    {
        Prove.Assume(1 <= grid.Length && grid.Length <= 200);
        Prove.Assume(Contract.ForAll(0, grid.Length, r => grid[r] != null && grid[r].Length == grid.Length));
        int expected = SumPositive(grid);
        return CountPositive(grid, 2) == expected;
    }

    static bool SameSequence(int[][] grid, int row, int col) =>
        Contract.ForAll(0, grid.Length, k => grid[row][k] == grid[k][col]);

    static int SumSameSequence(int[][] grid)
    {
        int total = 0;
        for (int r = 0; r < grid.Length; r++)
            for (int c = 0; c < grid.Length; c++)
                total += SameSequence(grid, r, c) ? 1 : 0;
        return total;
    }

    static bool SameRows(int[][] grid, int a, int b)
    {
        for (int k = 0; k < grid.Length; k++)
            if (grid[a][k] != grid[b][k]) return false;
        return true;
    }

    static int CountRows(int[][] grid)
    {
        int n = grid.Length, count = 0;
        for (int a = 0; a < n; a++)
            for (int b = 0; b < n; b++)
                if (SameRows(grid, a, b)) count++;
        return count;
    }

    // A one-cell square cannot expose a transposition error.
    [ProveFails("returns false")]
    static bool RowsInsteadOfColumns(int[][] grid)
    {
        Prove.Assume(1 <= grid.Length && grid.Length <= 200);
        Prove.Assume(Contract.ForAll(0, grid.Length, r => grid[r] != null && grid[r].Length == grid.Length));
        int expected = SumSameSequence(grid);
        return CountRows(grid) == expected;
    }

    static bool PastEnd(int[][] grid, int row, int col) => grid[row][col + 1] > 0;

    static int SumPastEnd(int[][] grid)
    {
        int total = 0;
        for (int r = 0; r < grid.Length; r++)
            for (int c = 0; c < grid.Length; c++)
                total += PastEnd(grid, r, c) ? 1 : 0;
        return total;
    }

    [ProveFails("reads a grid out of range")]
    static bool UnsafePairPredicate(int[][] grid)
    {
        Prove.Assume(1 <= grid.Length && grid.Length <= 200);
        Prove.Assume(Contract.ForAll(0, grid.Length, r => grid[r] != null && grid[r].Length == grid.Length));
        int expected = SumPastEnd(grid);
        return expected == CountPositive(grid, 1);
    }

    static bool ChangeCell(int[][] grid, int row, int col) => ++grid[row][col] > 0;

    static int SumChangeCell(int[][] grid)
    {
        int total = 0;
        for (int r = 0; r < grid.Length; r++)
            for (int c = 0; c < grid.Length; c++)
                total += ChangeCell(grid, r, c) ? 1 : 0;
        return total;
    }

    [ProveFails("skipped: a grid predicate that writes memory")]
    static bool MutatingPairPredicate(int[][] grid)
    {
        Prove.Assume(1 <= grid.Length && grid.Length <= 200);
        Prove.Assume(Contract.ForAll(0, grid.Length, r => grid[r] != null && grid[r].Length == grid.Length));
        return SumChangeCell(grid) == 0;
    }

    [Prove, NoThrow, NoOverflow]
    static bool SquareReads(int[][] grid, int row, int col)
    {
        Prove.Assume(1 <= grid.Length && grid.Length <= 200);
        Prove.Assume(Contract.ForAll(0, grid.Length, r => grid[r] != null && grid[r].Length == grid.Length));
        Prove.Assume(0 <= row && row < grid.Length && 0 <= col && col < grid.Length);
        int cell = grid[row][col];
        return grid.Length >= 1 && grid.Length <= 200 && grid[row].Length == grid.Length &&
            cell == grid[row][col];
    }

    [ProveFails("returns false")]
    static bool SquareNeedNotBeSymmetric(int[][] grid)
    {
        Prove.Assume(1 <= grid.Length && grid.Length <= 2);
        Prove.Assume(Contract.ForAll(0, grid.Length, r => grid[r] != null && grid[r].Length == grid.Length));
        return grid.Length == 1 || grid[0][1] == grid[1][0];
    }

    [ProveFails("reads a grid out of range")]
    static bool SquarePastColumn(int[][] grid)
    {
        Prove.Assume(1 <= grid.Length && grid.Length <= 1);
        Prove.Assume(Contract.ForAll(0, grid.Length, r => grid[r] != null && grid[r].Length == grid.Length));
        return grid[0][grid.Length] == 0;
    }

    [ProveFails("reads a grid out of range")]
    static bool SquareNegativeRow(int[][] grid)
    {
        Prove.Assume(1 <= grid.Length && grid.Length <= 2);
        Prove.Assume(Contract.ForAll(0, grid.Length, r => grid[r] != null && grid[r].Length == grid.Length));
        int row = -1;
        return grid[row][0] == 0;
    }

    [ProveFails("skipped: integer grids support only read-only row and cell access")]
    static bool SquareWrite(int[][] grid)
    {
        Prove.Assume(1 <= grid.Length && grid.Length <= 2);
        Prove.Assume(Contract.ForAll(0, grid.Length, r => grid[r] != null && grid[r].Length == grid.Length));
        grid[0][0] = 1;
        return true;
    }

    [ProveFails("skipped: integer grid reference identity")]
    static bool SquareRowIdentity(int[][] grid)
    {
        Prove.Assume(1 <= grid.Length && grid.Length <= 2);
        Prove.Assume(Contract.ForAll(0, grid.Length, r => grid[r] != null && grid[r].Length == grid.Length));
        return grid.Length == 1 || grid[0] != grid[1];
    }

    [ProveFails("returns false")]
    static bool SquareMissingShape(int[][] grid) => grid.Length > 0;

    // Lengths are independent until the caller explicitly relates them.
    [Prove, NoThrow, NoOverflow]
    static bool JaggedRows(int[][] grid)
    {
        Prove.Assume(grid.Length == 3 && grid[0] == null);
        Prove.Assume(grid[1] != null && grid[1].Length == 0);
        Prove.Assume(grid[2] != null && grid[2].Length == 4);
        int last = grid[2][3];
        return grid[0] == null && grid[1].Length == 0 && last == grid[2][3];
    }

    [ProveFails("reads the length of null")]
    static bool JaggedMissingRow(int[][] grid)
    {
        Prove.Assume(grid.Length == 1 && grid[0] == null);
        return grid[0].Length >= 0;
    }

    [ProveFails("reads a grid cell of null")]
    static bool JaggedMissingCell(int[][] grid)
    {
        Prove.Assume(grid.Length == 1 && grid[0] == null);
        return grid[0][0] == 0;
    }

    [ProveFails("reads a grid out of range")]
    static bool JaggedShortRow(int[][] grid)
    {
        Prove.Assume(grid.Length == 2 && grid[0] != null && grid[0].Length == 1);
        return grid[0][1] == 0;
    }

    static int CountRegions(char[][] grid)
    {
        int rows = grid.Length, cols = grid[0].Length;
        var visited = new bool[rows, cols];
        var queue = new Queue<(int, int)>();
        var directions = new[] { (-1, 0), (1, 0), (0, -1), (0, 1) };
        int count = 0;

        for (int r = 0; r < rows; r++)
        {
            for (int c = 0; c < cols; c++)
            {
                if (grid[r][c] != '1' || visited[r, c])
                    continue;

                count++;
                visited[r, c] = true;
                queue.Enqueue((r, c));

                while (queue.Count > 0)
                {
                    var (x, y) = queue.Dequeue();
                    foreach (var (dr, dc) in directions)
                    {
                        int nr = x + dr, nc = y + dc;
                        if (nr >= 0 && nr < rows && nc >= 0 && nc < cols &&
                            grid[nr][nc] == '1' && !visited[nr, nc])
                        {
                            visited[nr, nc] = true;
                            queue.Enqueue((nr, nc));
                        }
                    }
                }
            }
        }
        return count;
    }

    [Prove, NoThrow, NoOverflow]
    static bool CountsComponents(char[][] grid)
    {
        Prove.Assume(Prove.BinaryGrid(grid, 300, 300));
        int expected = Prove.Components4(grid, '1');
        return CountRegions(grid) == expected;
    }

    [ProveFails("skipped: grid induction: seed test")]
    static bool CountsWaterInstead(char[][] grid)
    {
        Prove.Assume(Prove.BinaryGrid(grid, 40, 60));
        int expected = Prove.ComponentCount(Prove.Cells(grid, '0'), Adjacency.Orthogonal);
        return CountRegions(grid) == expected;
    }

    [ProveFails("returns false")]
    static bool ExtraComponent(char[][] grid)
    {
        Prove.Assume(Prove.BinaryGrid(grid, 20, 30));
        int expected = Prove.ComponentCount(Prove.Cells(grid, '1'), Adjacency.Orthogonal);
        return CountRegions(grid) + 1 == expected;
    }

    // The caller compensates for the initial count. The candidate
    // summary assumes zero, so it cannot refute this true property.
    static int CountFromOne(char[][] grid)
    {
        int rows = grid.Length, cols = grid[0].Length;
        var visited = new bool[rows, cols];
        var queue = new Queue<(int, int)>();
        var directions = new[] { (-1, 0), (1, 0), (0, -1), (0, 1) };
        int count = 1;

        for (int r = 0; r < rows; r++)
        {
            for (int c = 0; c < cols; c++)
            {
                if (grid[r][c] != '1' || visited[r, c])
                    continue;

                count++;
                visited[r, c] = true;
                queue.Enqueue((r, c));

                while (queue.Count > 0)
                {
                    var (x, y) = queue.Dequeue();
                    foreach (var (dr, dc) in directions)
                    {
                        int nr = x + dr, nc = y + dc;
                        if (nr >= 0 && nr < rows && nc >= 0 && nc < cols &&
                            grid[nr][nc] == '1' && !visited[nr, nc])
                        {
                            visited[nr, nc] = true;
                            queue.Enqueue((nr, nc));
                        }
                    }
                }
            }
        }
        return count;
    }

    [ProveFails("skipped: grid induction: incorrect initial count")]
    static bool OffsetTraversal(char[][] grid)
    {
        Prove.Assume(Prove.BinaryGrid(grid, 20, 30));
        int expected = Prove.Components4(grid, '1');
        return CountFromOne(grid) == expected + 1;
    }

    [ProveFails("skipped: grid induction: seed test")]
    static bool UnprovedGridExit(char[][] grid)
    {
        Prove.Assume(Prove.BinaryGrid(grid, 1, 1));
        int water = Prove.Components4(grid, '0');
        return CountRegions(grid) == 1 - water;
    }
}
