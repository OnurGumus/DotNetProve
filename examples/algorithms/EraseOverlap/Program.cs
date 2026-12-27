var random = new Random(435);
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
        Array.Sort(chosen, (a,b) => a[0].CompareTo(b[0]));
        if (chosen.Zip(chosen.Skip(1)).All(p => p.First[1] <= p.Second[0]))
            best = Math.Min(best, ranges.Length - chosen.Length);
    }
    if (new Solution().EraseOverlapIntervals(ranges) != best) throw new Exception();
}
if (new Solution().EraseOverlapIntervals([[int.MinValue, 0],[0, int.MaxValue]]) != 0) throw new Exception();
Console.WriteLine("Non-overlapping Intervals passed.");
