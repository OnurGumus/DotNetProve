var random = new Random(215);
var solver = new Solution();
for (int n = 1; n <= 105; n++)
{
    int[] a = Enumerable.Range(0, n).Select(_ => random.Next(-8, 9)).ToArray();
    int[] sorted = a.OrderDescending().ToArray();
    for (int k = 1; k <= n; k++)
        if (solver.FindKthLargest(a, k) != sorted[k-1]) throw new Exception($"Rank {k}");
}
var limits = Enumerable.Repeat(-10000, 100000).ToArray();
limits[99999] = 10000;
if (solver.FindKthLargest(limits, 1) != 10000 || solver.FindKthLargest(limits, 2) != -10000)
    throw new Exception();
Console.WriteLine("Kth Largest Element in an Array passed.");
