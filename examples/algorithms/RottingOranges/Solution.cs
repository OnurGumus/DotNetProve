/// <summary>LeetCode 994. Start all rotten cells at minute zero so their waves spread together.</summary>
public class Solution
{
    /// <summary>Any remaining fresh cell precludes a finite completion time.</summary>
    internal static int Finish(int fresh, int minutes) =>
        fresh == 0 ? minutes : -1;

    /// <summary>A first discovery crosses one edge from the current FIFO layer.</summary>
    internal static int Arrival(int layer) =>
        layer + 1;

    /// <summary>Only fresh cells change. Mark them immediately so simultaneous sources cannot count twice.</summary>
    internal static bool Infect(int[] row, int column)
    {
        if (row[column] != 1) return false;
        row[column] = 2;
        return true;
    }

    /// <summary>Use the time of the last infection, or report an unreachable fresh orange.</summary>
    public int OrangesRotting(int[][] grid)
    {
        int rows = grid.Length, cols = grid[0].Length;
        int fresh = 0, minutes = 0;
        var work = new Queue<(int, int, int)>();
        for (int r = 0; r < rows; ++r)
            for (int c = 0; c < cols; ++c)
                if (grid[r][c] == 1) fresh++;
                else if (grid[r][c] == 2) work.Enqueue((r, c, 0));

        void Spread(int r, int c, int time)
        {
            if (r < 0 || r >= rows || c < 0 || c >= cols || !Infect(grid[r], c)) return;
            fresh--;
            minutes = time;
            work.Enqueue((r, c, time));
        }
        while (work.TryDequeue(out var item))
        {
            var (r, c, time) = item;
            int next = Arrival(time);
            Spread(r - 1, c, next);
            Spread(r + 1, c, next);
            Spread(r, c - 1, next);
            Spread(r, c + 1, next);
        }
        return Finish(fresh, minutes);
    }
}
