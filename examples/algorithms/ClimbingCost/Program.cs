for (int n = 2; n <= 12; n++)
for (int mask = 0; mask < 1 << n; mask++)
{
    int[] cost = Enumerable.Range(0,n).Select(i => ((mask >> i) & 1) * 999).ToArray();
    int Pay(int i) => i >= n ? 0 : cost[i] + Math.Min(Pay(i+1), Pay(i+2));
    if (new Solution().MinCostClimbingStairs(cost) != Math.Min(Pay(0),Pay(1))) throw new Exception();
}
Console.WriteLine("Min Cost Climbing Stairs passed.");
