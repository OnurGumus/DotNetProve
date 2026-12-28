var random = new Random(2542);
var solver = new Solution();
for (int round = 0; round < 200; round++)
{
    int n = random.Next(1, 12);
    int[] Make() => Enumerable.Range(0, n).Select(_ => random.Next(8)).ToArray();
    int[] a = Make(), b = Make();
    int[] originalA = (int[])a.Clone(), originalB = (int[])b.Clone();
    var expected = new long[n+1];
    for (int mask = 1; mask < (1 << n); mask++)
    {
        int[] indices = Enumerable.Range(0, n).Where(i => (mask & (1 << i)) != 0).ToArray();
        long score = indices.Sum(i => (long)a[i]) * indices.Min(i => b[i]);
        expected[indices.Length] = Math.Max(expected[indices.Length], score);
    }
    for (int k = 1; k <= n; k++)
        if (solver.MaxScore(a, b, k) != expected[k]) throw new Exception($"Selection of {k}");
    if (!a.SequenceEqual(originalA) || !b.SequenceEqual(originalB)) throw new Exception("Inputs changed");
}
int[] shared = [2, 5, 1, 5];
if (solver.MaxScore(shared, shared, 2) != 50 || !shared.SequenceEqual(new[] { 2, 5, 1, 5 }))
    throw new Exception("Aliased inputs with ties");
var large = Enumerable.Repeat(100000, 100000).ToArray();
if (solver.MaxScore(large, large, large.Length) != 1000000000000000L) throw new Exception();
Console.WriteLine("Maximum Subsequence Score passed.");
