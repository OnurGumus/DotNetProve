// Collapse reachability by transitive closure. Count distinct rows.
for (int mask = 0; mask < 32768; mask++)
{
    var graph = Enumerable.Range(0, 6).Select(_ => new int[6]).ToArray();
    int bit = 1;
    for (int i = 0; i < 6; i++)
    {
        graph[i][i] = 1;
        for (int j = 0; j < i; j++, bit <<= 1)
            graph[i][j] = graph[j][i] = (mask & bit) == 0 ? 0 : 1;
    }
    var closure = graph.Select(row => row.ToArray()).ToArray();
    for (int k = 0; k < 6; k++)
        for (int i = 0; i < 6; i++)
            for (int j = 0; j < 6; j++)
                closure[i][j] |= closure[i][k] & closure[k][j];
    int expected = closure.Select(row => string.Concat(row)).Distinct().Count();
    if (new Solution().FindCircleNum(graph) != expected) throw new Exception($"{mask}");
}
Console.WriteLine("Number of Provinces passed.");
