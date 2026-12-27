int inputs = 0, rows = 0;
for (int k = 2; k <= 9; k++)
for (int n = 1; n <= 60; n++)
{
    var reference = new HashSet<string>();
    for (int mask = 0; mask < 512; mask++)
    {
        var values = Enumerable.Range(1,9).Where(x => (mask & (1 << (x-1))) != 0).ToArray();
        if (values.Length == k && values.Sum() == n) reference.Add(string.Join(",", values));
    }
    inputs++;
    rows += reference.Count;
    foreach (var row in new Solution().CombinationSum3(k,n))
        if (!reference.Remove(string.Join(",", row))) throw new Exception();
    if (reference.Count != 0) throw new Exception();
}
// All 2^9 subsets except the empty set and the nine singletons.
if (inputs != 480 || rows != 502) throw new Exception("Incomplete subset enumeration");
Console.WriteLine($"Combination Sum III passed for {inputs} inputs and {rows} rows.");
