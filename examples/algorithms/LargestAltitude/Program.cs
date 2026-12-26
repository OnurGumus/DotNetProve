var solution = new Solution();
int passed = 0;

void Check(int[] gain, int expected)
{
    int actual = solution.LargestAltitude(gain);
    if (actual != expected)
        throw new Exception($"[{string.Join(",", gain)}] gave {actual}, expected {expected}.");
    passed++;
}

void Generate(int[] gain, int i)
{
    if (i == gain.Length)
    {
        // Recompute each prefix from scratch, including the empty one.
        Check(gain, Enumerable.Range(0, gain.Length + 1).Max(n => gain.Take(n).Sum()));
        return;
    }
    for (int x = -2; x <= 2; x++)
    {
        gain[i] = x;
        Generate(gain, i + 1);
    }
}

for (int n = 1; n <= 7; n++) Generate(new int[n], 0);
Check([-5, 1, 5, 0, -7], 1);
Check([-4, -3, -2, -1, 4, 3, 2], 0);
Check(Enumerable.Repeat(100, 100).ToArray(), 10000);
Check(Enumerable.Repeat(-100, 100).ToArray(), 0);
Console.WriteLine($"{passed} tests passed.");
