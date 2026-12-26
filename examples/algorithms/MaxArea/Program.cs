var solution = new Solution();
int passed = 0;

void Check(int[] height, int expected)
{
    int[] before = height.ToArray();
    if (solution.MaxArea(height) != expected || !height.SequenceEqual(before))
        throw new Exception($"Incorrect area or changed input of length {height.Length}.");
    passed++;
}

void Generate(int[] h, int i)
{
    if (i == h.Length)
    {
        int best = 0;
        for (int a = 0; a < h.Length; a++)
            for (int b = a + 1; b < h.Length; b++)
                best = Math.Max(best, (b - a) * Math.Min(h[a], h[b]));
        Check(h, best);
        return;
    }
    for (int x = 0; x <= 4; x++)
    {
        h[i] = x;
        Generate(h, i + 1);
    }
}

for (int n = 2; n <= 7; n++) Generate(new int[n], 0);
Check([1, 8, 6, 2, 5, 4, 8, 3, 7], 49);
Check(new int[100000], 0);
Check(Enumerable.Repeat(10000, 100000).ToArray(), 999990000);
Console.WriteLine($"{passed} tests passed.");
