/// <summary>LeetCode 1926. Breadth-first search reaches each open cell at its shortest distance.</summary>
public class Solution
{
    /// <summary>A boundary cell qualifies only after at least one move.</summary>
    internal static bool Exit(int r, int c, int rows, int cols, int distance) =>
        distance > 0 && (r == 0 || r == rows - 1 || c == 0 || c == cols - 1);

    /// <summary>Mark cells when enqueuing them. One cell can be reached from several parents.</summary>
    public int NearestExit(char[][] maze, int[] entrance)
    {
        int rows = maze.Length, cols = maze[0].Length;
        var work = new Queue<(int, int, int)>();
        var seen = new bool[rows, cols];
        void Visit(int r, int c, int distance)
        {
            if (r < 0 || r >= rows || c < 0 || c >= cols || maze[r][c] != '.' || seen[r, c]) return;
            seen[r, c] = true;
            work.Enqueue((r, c, distance));
        }
        Visit(entrance[0], entrance[1], 0);
        while (work.TryDequeue(out var item))
        {
            var (r, c, d) = item;
            if (Exit(r, c, rows, cols, d)) return d;
            Visit(r - 1, c, d + 1);
            Visit(r + 1, c, d + 1);
            Visit(r, c - 1, d + 1);
            Visit(r, c + 1, d + 1);
        }
        return -1;
    }
}
