var random = new Random(1466);
for (int sample = 0; sample < 180; sample++)
{
    int n = random.Next(2, 10);
    var roads = Enumerable.Range(1, n - 1).Select(i => new[] { i, random.Next(i) }).ToArray();
    foreach (var road in roads) if (random.Next(2) == 0) Array.Reverse(road);
    int best = n;
    for (int mask = 0; mask < (1 << (n - 1)); mask++)
    {
        var ok = new bool[n];
        ok[0] = true;
        for (int pass = 1; pass < n; pass++)
            for (int i = 0; i < roads.Length; i++)
            {
                int d = (mask >> i) & 1;
                ok[roads[i][d]] |= ok[roads[i][1-d]];
            }
        if (ok.All(x => x)) best = Math.Min(best, System.Numerics.BitOperations.PopCount((uint)mask));
    }
    if (new Solution().MinReorder(n, roads) != best) throw new Exception();
}
Console.WriteLine("Reorder Routes to Make All Paths Lead to the City Zero passed.");
