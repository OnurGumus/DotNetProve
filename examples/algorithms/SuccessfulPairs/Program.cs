var random = new Random(2300);
for (int i = 0; i < 1000; i++)
{
    int[] a = [1, random.Next(1, 100001), 100000, 2];
    int[] b = [100000, 1, 1, random.Next(1, 100001)];
    long target = i == 0 ? 10000000000L : random.NextInt64(1, 10000000001L);
    var expected = a.Select(s => b.Count(p => (long)p * s >= target)).ToArray();
    if (!new Solution().SuccessfulPairs(a,b,target).SequenceEqual(expected)) throw new Exception();
}
int[] shared = [3, 1, 2];
if (!new Solution().SuccessfulPairs(shared, shared, 4).SequenceEqual(new[] { 2, 0, 2 }))
    throw new Exception("Sorting changed the spell order.");
int[] duplicate = [3, 2, 1, 2];
if (!new Solution().SuccessfulPairs([3, 1, 6], duplicate, 6).SequenceEqual(new[] { 3, 0, 4 }) ||
    !duplicate.SequenceEqual(new[] { 3, 2, 1, 2 }))
    throw new Exception("duplicate threshold or sorted caller input");
Console.WriteLine("Successful Pairs of Spells and Potions passed.");
