var solution = new Solution();
int passed = 0;

// Independent oracle. Union each land cell with its left and upper neighbours.
int Components(char[][] grid)
{
    int rows = grid.Length, cols = grid[0].Length, count = 0;
    int[] parent = Enumerable.Range(0, rows * cols).ToArray();
    int Find(int x)
    {
        while (x != parent[x])
        {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        return x;
    }
    void Union(int x, int y)
    {
        int a = Find(x), b = Find(y);
        if (a == b) return;
        parent[a] = b;
        count--;
    }
    for (int r = 0; r < rows; r++)
        for (int c = 0; c < cols; c++)
            if (grid[r][c] == '1')
            {
                int i = r * cols + c;
                count++;
                if (r > 0 && grid[r - 1][c] == '1') Union(i, i - cols);
                if (c > 0 && grid[r][c - 1] == '1') Union(i, i - 1);
            }
    return count;
}

void Check(char[][] grid)
{
    var before = grid.Select(row => new string(row)).ToArray();
    int expected = Components(grid);
    int actual = solution.NumIslands(grid);
    if (expected != actual || !before.SequenceEqual(grid.Select(row => new string(row))))
        throw new Exception($"Expected {expected}, got {actual} for {string.Join("/", before.Take(4))}");
    passed++;
}

char[][] Make(int m, int n, Func<int, int, bool> land) =>
    Enumerable.Range(0, m).Select(r => Enumerable.Range(0, n).Select(c => land(r, c) ? '1' : '0').ToArray()).ToArray();

Check(["11110".ToCharArray(), "11010".ToCharArray(), "11000".ToCharArray(), "00000".ToCharArray()]);
Check(["11000".ToCharArray(), "11000".ToCharArray(), "00100".ToCharArray(), "00011".ToCharArray()]);
for (int m = 1; m <= 4; m++)
    for (int n = 1; n <= 4; n++)
        for (int bits = 0; bits < 1 << (m * n); bits++)
            Check(Make(m, n, (r, c) => (bits & (1 << (r * n + c))) != 0));

Check(Make(300, 300, (_, _) => true));
Check(Make(300, 300, (_, _) => false));
Check(Make(300, 300, (r, c) => (r + c) % 2 == 0));
Check(Make(300, 300, (r, c) => r % 2 == 0 || c == (r % 4 == 1 ? 0 : 299)));
Check(Enumerable.Repeat("101".ToCharArray(), 300).ToArray());
var random = new Random(42);
for (int i = 0; i < 100; i++)
    Check(Make(random.Next(1, 301), random.Next(1, 301), (_, _) => random.Next(2) == 0));
Console.WriteLine($"{passed} grids passed.");
