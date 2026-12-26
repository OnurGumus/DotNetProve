var solution = new Solution();
int passed = 0;

void Check(int[] nums, int k, double expected)
{
    double result = solution.FindMaxAverage(nums, k);
    if (result != expected) throw new Exception($"Expected {expected}, got {result} for k={k}.");
    passed++;
}

void Generate(int[] a, int i)
{
    if (i == a.Length)
    {
        for (int k = 1; k <= a.Length; k++)
        {
            long maximum = long.MinValue;
            for (int start = 0; start + k <= a.Length; start++)
            {
                long sum = 0;
                for (int t = start; t < start + k; t++) sum += a[t];
                maximum = Math.Max(maximum, sum);
            }
            Check(a, k, (double)maximum / k);
        }
        return;
    }
    for (int x = -2; x <= 2; x++)
    {
        a[i] = x;
        Generate(a, i + 1);
    }
}

for (int n = 1; n <= 6; n++) Generate(new int[n], 0);
Check([1, 12, -5, -6, 50, 3], 4, 12.75);
Check(Enumerable.Repeat(-10000, 100000).ToArray(), 100000, -10000);
Check(Enumerable.Repeat(10000, 100000).ToArray(), 100000, 10000);
Check([.. Enumerable.Repeat(-10000, 99999), 10000], 1, 10000);
Console.WriteLine($"{passed} tests passed.");
