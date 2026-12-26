var solution = new Solution();
int passed = 0;
void Check(int[][] grid, int expected)
{
    if (solution.EqualPairs(grid) != expected)
        throw new Exception($"Wrong count for side {grid.Length}, expected {expected}.");
    passed++;
}

// Enumerate every small two-valued matrix. Grouping by content gives an
// independent count, including all combinations of repeated rows and columns.
for (int n = 1; n <= 3; n++)
for (int bits = 0; bits < 1 << (n * n); bits++)
{
    int[] indices = Enumerable.Range(0, n).ToArray();
    int[][] grid = indices.Select(r => indices.Select(c => 1 + ((bits >> (n * r + c)) & 1)).ToArray()).ToArray();
    var rows = grid.CountBy(row => string.Join(",", row)).ToDictionary();
    int expected = indices.Sum(c => rows.GetValueOrDefault(string.Join(",", grid.Select(row => row[c]))));
    Check(grid, expected);
}
Check([[3,2,1],[1,7,6],[2,7,7]], 1);
Check([[3,1,2,2],[1,4,4,5],[2,4,2,2],[2,4,2,2]], 3);
Check(Enumerable.Repeat(Enumerable.Repeat(100000, 200).ToArray(), 200).ToArray(), 40000);
Console.WriteLine($"{passed} tests passed.");
