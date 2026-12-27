var random = new Random(452);
for (int trial = 0; trial < 1200; trial++)
{
    int[][] ranges = Enumerable.Range(0,random.Next(1,9)).Select(_ =>
    {
        int a = random.Next(-8,9);
        return new[] { a, a + random.Next(1,7) };
    }).ToArray();
    int best = ranges.Length;
    for (int mask = 0; mask < 1 << ranges.Length; mask++)
    {
        var chosen = ranges.Where((_,i) => (mask & (1 << i)) != 0).ToArray();
        if (ranges.All(r => chosen.Any(c => r[0] <= c[1] && c[1] <= r[1])))
            best = Math.Min(best, chosen.Length);
    }
    if (new Solution().FindMinArrowShots(ranges) != best) throw new Exception();
}
if (new Solution().FindMinArrowShots([[int.MinValue, 0],[0, int.MaxValue]]) != 1) throw new Exception();
int[] repeated = [5, 8];
int[][] tied = [repeated, [1, 4], repeated, [3, 4]];
if (new Solution().FindMinArrowShots(tied) != 2 ||
    !tied.Select(r => r[1]).SequenceEqual(new[] { 4, 4, 8, 8 }) ||
    tied.Count(row => ReferenceEquals(row, repeated)) != 2)
    throw new Exception("tied ends or repeated row");
Console.WriteLine("Minimum Number of Arrows to Burst Balloons passed.");
