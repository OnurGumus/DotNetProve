for (int k = 2; k <= 9; k++)
for (int n = 1; n <= 60; n++)
{
    var reference = new HashSet<string>();
    for (int mask = 1; mask < 512; mask++)
    {
        var values = Enumerable.Range(1,9).Where(x => (mask & (1 << (x-1))) != 0).ToArray();
        if (values.Length == k && values.Sum() == n) reference.Add(string.Join(",", values));
    }
    foreach (var row in new Solution().CombinationSum3(k,n))
        if (!reference.Remove(string.Join(",", row))) throw new Exception();
    if (reference.Count != 0) throw new Exception();
}
Console.WriteLine("Combination Sum III passed.");
