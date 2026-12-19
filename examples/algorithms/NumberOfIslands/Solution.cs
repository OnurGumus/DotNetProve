public class Solution
{
    public int NumIslands(char[][] grid)
    {
        int rows = grid.Length, cols = grid[0].Length;
        var visited = new bool[rows * cols];
        var queue = new Queue<(int, int)>();
        var directions = new[] { (-1, 0), (1, 0), (0, -1), (0, 1) };
        int count = 0;

        for (int r = 0; r < rows; r++)
        {
            for (int c = 0; c < cols; c++)
            {
                if (grid[r][c] != '1' || visited[r * cols + c])
                    continue;

                count++;
                visited[r * cols + c] = true;
                queue.Enqueue((r, c));

                while (queue.Count > 0)
                {
                    var (x, y) = queue.Dequeue();
                    foreach (var (dr, dc) in directions)
                    {
                        int nr = x + dr, nc = y + dc;
                        if (nr >= 0 && nr < rows && nc >= 0 && nc < cols &&
                            grid[nr][nc] == '1' && !visited[nr * cols + nc])
                        {
                            visited[nr * cols + nc] = true;
                            queue.Enqueue((nr, nc));
                        }
                    }
                }
            }
        }
        return count;
    }
}
