for (int rows = 1; rows <= 3; rows++)
for (int cols = 1; cols <= 3; cols++)
for (int mask = 0; mask < 1 << (rows * cols); mask++)
{
    int n = rows * cols;
    var grid = Enumerable.Range(0, rows).Select(r => Enumerable.Range(0, cols)
        .Select(c => (mask & (1 << (r*cols+c))) == 0 ? '.' : '+').ToArray()).ToArray();
    bool Open(int i) => grid[i/cols][i%cols] == '.';
    var distance = new int[n,n];
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            distance[i,j] = Open(i) && Open(j) && Math.Abs(i/cols-j/cols)+Math.Abs(i%cols-j%cols) == 1 ? 1 : 99;
    for (int k = 0; k < n; k++)
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                distance[i,j] = Math.Min(distance[i,j], distance[i,k] + distance[k,j]);
    for (int i = 0; i < n; i++)
    {
        if (!Open(i)) continue;
        int best = Enumerable.Range(0, n).Where(j => j != i &&
            (j/cols == 0 || j/cols == rows-1 || j%cols == 0 || j%cols == cols-1))
            .Select(j => distance[i,j]).DefaultIfEmpty(99).Min();
        if (new Solution().NearestExit(grid, new[] { i/cols, i%cols }) != (best == 99 ? -1 : best))
            throw new Exception($"Maze {mask} from {i}");
    }
}
Console.WriteLine("Nearest Exit from Entrance in Maze passed.");
