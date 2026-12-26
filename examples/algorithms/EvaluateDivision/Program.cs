var random = new Random(399);
for (int round = 0; round < 60; round++)
{
    string[] names = { "u", "v", "w", "x", "y", "z", "absent" };
    double[] scale = names.Select(_ => 1 + random.NextDouble() * 8).ToArray();
    (int i, int j)[] links = { (0,1), (2,1), (2,3), (3,0), (4,5) };
    var edges = links.Select(e => (IList<string>)new[] { names[e.i], names[e.j] }).ToArray();
    var values = links.Select(e => scale[e.i] / scale[e.j]).ToArray();
    var queries = (from a in names from b in names select (IList<string>)new[] { a, b }).ToArray();
    var answer = new Solution().CalcEquation(edges, values, queries);
    if (answer.Length != queries.Length) throw new Exception();
    for (int k = 0; k < answer.Length; k++)
    {
        int i = k / names.Length, j = k % names.Length;
        double expected = i < 6 && j < 6 && i / 4 == j / 4 ? scale[i] / scale[j] : -1;
        if (!double.IsFinite(answer[k]) || Math.Abs(answer[k] - expected) > 1e-10)
            throw new Exception($"Wrong ratio for {i}, {j}");
    }
}
Console.WriteLine("Evaluate Division passed.");
