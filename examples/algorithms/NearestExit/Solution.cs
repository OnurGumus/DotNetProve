/// <summary>LeetCode 1926. Breadth-first search reaches each open cell at its shortest distance.</summary>
public class Solution
{
    /// <summary>A first discovery crosses one edge from the current FIFO layer.</summary>
    internal static int Arrival(int layer) =>
        layer + 1;

    /// <summary>A boundary cell qualifies only after at least one move.</summary>
    internal static bool Exit(int r, int c, int rows, int cols, int distance) =>
        distance > 0 && (r == 0 || r == rows - 1 || c == 0 || c == cols - 1);

    /// <summary>Only the first approach to an open cell can schedule it.</summary>
    internal static bool Mark(char[] row, bool[] seen, int column)
    {
        if (column < 0 || column >= row.Length || row[column] != '.' || seen[column]) return false;
        seen[column] = true;
        return true;
    }

    /// <summary>Mark cells when enqueuing them. One cell can be reached from several parents.</summary>
    public int NearestExit(char[][] maze, int[] entrance)
    {
        int rows = maze.Length, cols = maze[0].Length;
        var work = new Queue<(int, int, int)>();
        var seen = new bool[rows][];
        for (int i = 0; i < rows; ++i) seen[i] = new bool[cols];
        void Visit(int r, int c, int distance)
        {
            if (r < 0 || r >= rows || !Mark(maze[r], seen[r], c)) return;
            work.Enqueue((r, c, distance));
        }
        Visit(entrance[0], entrance[1], 0);
        while (work.TryDequeue(out var item))
        {
            var (r, c, d) = item;
            if (Exit(r, c, rows, cols, d)) return d;
            int next = Arrival(d);
            Visit(r - 1, c, next);
            Visit(r + 1, c, next);
            Visit(r, c - 1, next);
            Visit(r, c + 1, next);
        }
        return -1;
    }
}
