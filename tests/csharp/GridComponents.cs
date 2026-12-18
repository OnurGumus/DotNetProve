using System.Collections.Generic;

public static class GridTraversal
{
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
        int expected = Prove.Components4(grid, '0');
        return CountRegions(grid) == expected;
    }

    [ProveFails("returns false")]
    static bool ExtraComponent(char[][] grid)
    {
        Prove.Assume(Prove.BinaryGrid(grid, 20, 30));
        int expected = Prove.Components4(grid, '1');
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
