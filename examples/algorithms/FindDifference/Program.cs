var solution = new Solution();
int passed = 0;
void Check(int[] a, int[] b)
{
    var left = a.Except(b).Order().ToArray();
    var right = b.Except(a).Order().ToArray();
    var rows = solution.FindDifference(a, b);
    // Sorting permits either output order. Any duplicate still fails SequenceEqual.
    if (rows.Count != 2 || !rows[0].Order().SequenceEqual(left) || !rows[1].Order().SequenceEqual(right))
        throw new Exception($"Wrong differences for [{string.Join(",", a)}] and [{string.Join(",", b)}].");
    passed++;
}

var inputs = new List<int[]>();
void Generate(int[] prefix)
{
    if (prefix.Length > 0) inputs.Add(prefix);
    if (prefix.Length < 4)
        foreach (int x in new[] { -1, 0, 1 }) Generate([.. prefix, x]);
}
Generate([]);
foreach (var a in inputs)
    foreach (var b in inputs) Check(a, b);
Check([1, 2, 3], [2, 4, 6]);
Check([1, 2, 3, 3], [1, 1, 2, 2]);
Check(Enumerable.Range(-1000, 1000).ToArray(), Enumerable.Range(1, 1000).ToArray());
Check(Enumerable.Repeat(-1000, 1000).ToArray(), Enumerable.Repeat(1000, 1000).ToArray());
Console.WriteLine($"{passed} tests passed.");
