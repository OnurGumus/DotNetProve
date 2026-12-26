var solution = new Solution();
int passed = 0;

void Check(int[] input, int target, int expected)
{
    int[] before = input.ToArray();
    if (solution.MaxOperations(input, target) != expected || !before.SequenceEqual(input))
        throw new Exception($"Wrong result or changed input for target {target}.");
    passed++;
}

// The first available index can remain unused or pair with any legal partner.
int Best(int[] a, int k, int mask)
{
    if (mask == 0) return 0;
    int i = System.Numerics.BitOperations.TrailingZeroCount((uint)mask);
    int rest = mask ^ (1 << i);
    int best = Best(a, k, rest);
    for (int j = i + 1; j < a.Length; j++)
        if ((rest & (1 << j)) != 0 && a[i] + a[j] == k)
            best = Math.Max(best, 1 + Best(a, k, rest ^ (1 << j)));
    return best;
}

void Generate(int[] a, int i)
{
    if (i == a.Length)
    {
        for (int k = 1; k <= 8; k++) Check(a, k, Best(a, k, (1 << a.Length) - 1));
        return;
    }
    for (int x = 1; x <= 4; x++)
    {
        a[i] = x;
        Generate(a, i + 1);
    }
}

for (int n = 1; n <= 7; n++) Generate(new int[n], 0);
Check([1, 999999999, 1000000000, 500000000, 500000000], 1000000000, 2);
Check(Enumerable.Repeat(1, 100000).ToArray(), 2, 50000);
Check(Enumerable.Range(1, 100000).ToArray(), 100001, 50000);
Console.WriteLine($"{passed} tests passed.");
