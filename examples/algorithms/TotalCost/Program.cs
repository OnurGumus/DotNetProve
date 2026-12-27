var solver = new Solution();
// The tied first choice exposes a cheaper second hire only on the left.
if (solver.TotalCost([2, 1, 2, 2], 2, 1) != 3 || solver.TotalCost([1], 1, 1) != 1)
    throw new Exception("tie or singleton");
var random = new Random(2462);
for (int round = 0; round < 600; round++)
{
    int n = random.Next(1, 25);
    int[] costs = Enumerable.Range(0, n).Select(_ => random.Next(1, 7)).ToArray();
    int candidates = random.Next(1, n + 1);
    var live = Enumerable.Range(0, n).ToList();
    long total = 0;
    for (int k = 1; k <= n; k++)
    {
        int i = live.Take(candidates).Union(live.TakeLast(candidates)).MinBy(j => (costs[j], j));
        live.Remove(i);
        total += costs[i];
        if (solver.TotalCost(costs, k, candidates) != total) throw new Exception($"Round {round}, k={k}");
    }
}
if (solver.TotalCost(Enumerable.Repeat(100000, 100000).ToArray(), 100000, 100000) != 10000000000L)
    throw new Exception();
Console.WriteLine("Total Cost to Hire K Workers passed.");
