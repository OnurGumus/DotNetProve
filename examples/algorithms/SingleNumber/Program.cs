var rng = new Random(136);
foreach (int unique in new[] { int.MinValue, -30000, -1, 0, 1, 30000, int.MaxValue })
for (int count = 0; count <= 100; count++)
{
    var a = Enumerable.Range(2, count).SelectMany(i => new[] { i, i }).Append(unique).ToArray();
    rng.Shuffle(a);
    if (new Solution().SingleNumber(a) != unique) throw new Exception();
}
Console.WriteLine("Single Number passed.");
