/// <summary>LeetCode 1926. Breadth-first search reaches each open cell at its shortest distance.</summary>
public class Solution
{
    private static bool Exit(int row, int col, int rows, int cols, int distance) =>
        distance > 0 && (row == 0 || row == rows - 1 || col == 0 || col == cols - 1);

    public int NearestExit(char[][] maze, int[] entrance)
    {
        int rows = maze.Length, cols = maze[0].Length;
        var seen = new bool[rows * cols];
        var work = new Queue<(int, int, int)>();
        (int, int)[] moves = { (-1, 0), (1, 0), (0, -1), (0, 1) };
        int answer = -1;
        int startRow = entrance[0], startCol = entrance[1];
        seen[startRow * cols + startCol] = true;
        work.Enqueue((startRow, startCol, 0));

        while (work.Count > 0)
        {
            var (r, c, d) = work.Dequeue();
            if (answer < 0 && Exit(r, c, rows, cols, d)) answer = d;
            for (int k = 0; k < moves.Length; k++)
            {
                var (dr, dc) = moves[k];
                int y = r + dr, x = c + dc;
                if (y >= 0 && y < rows && x >= 0 && x < cols &&
                    maze[y][x] == '.' && !seen[y * cols + x])
                {
                    seen[y * cols + x] = true;
                    work.Enqueue((y, x, d + 1));
                }
            }
        }
        return answer;
    }
}
