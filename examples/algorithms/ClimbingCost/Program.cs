// A mask marks paid stairs. Two consecutive omissions would require a
// jump of at least three, including at the start or the top.
var solution = new Solution();
for (int n = 2; n <= 12; n++)
{
    int[] routes = Enumerable.Range(0, 1 << n).Where(route =>
    {
        int skipped = (1 << n) - 1 - route;
        return (skipped & (skipped >> 1)) == 0;
    }).ToArray();
    for (int mask = 0; mask < 1 << n; mask++)
    {
        int[] cost = Enumerable.Range(0, n).Select(i => ((mask >> i) & 1) * 999).ToArray();
        int expected = routes.Min(route => System.Numerics.BitOperations.PopCount((uint)(route & mask))) * 999;
        if (solution.MinCostClimbingStairs(cost) != expected)
            throw new Exception($"Wrong minimum for {n} stairs, cost mask {mask}.");
    }
}
if (solution.MinCostClimbingStairs([10, 15, 20]) != 15) throw new Exception("Start at stair one.");
Console.WriteLine("Min Cost Climbing Stairs passed.");
