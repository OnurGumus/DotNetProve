/// <summary>LeetCode 994. Start all rotten cells at minute zero so their waves spread together.</summary>
public class Solution
{
    public int OrangesRotting(int[][] grid)
    {
        int rows = grid.Length, cols = grid[0].Length;
        var work = new Queue<(int, int, int)>();
        (int, int)[] moves = { (-1, 0), (1, 0), (0, -1), (0, 1) };
        int fresh = 0, minutes = 0;
        for (int i = 0; i < rows; i++)
            for (int j = 0; j < cols; j++)
            {
                if (grid[i][j] == 1) fresh++;
                if (grid[i][j] == 2) work.Enqueue((i, j, 0));
            }

        while (work.Count > 0)
        {
            var (r, c, d) = work.Dequeue();
            minutes = d;
            for (int k = 0; k < moves.Length; k++)
            {
                var (dr, dc) = moves[k];
                int y = r + dr, x = c + dc;
                if (y >= 0 && y < rows && x >= 0 && x < cols && grid[y][x] == 1)
                {
                    grid[y][x] = 2;
                    fresh--;
                    work.Enqueue((y, x, d + 1));
                }
            }
        }
        return fresh == 0 ? minutes : -1;
    }
}
