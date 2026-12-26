void Check(int[] a)
{
    int p = new Solution().FindPeakElement(a);
    if ((uint)p >= a.Length || p > 0 && a[p] <= a[p-1] || p+1 < a.Length && a[p] <= a[p+1]) throw new Exception();
}
Check([int.MinValue]);
Check([int.MaxValue, int.MinValue, int.MaxValue]);
for (int mask = 0; mask < 8192; mask++)
{
    int[] a = new int[14];
    for (int i = 1; i < a.Length; i++) a[i] = a[i-1] + (((mask >> (i-1)) & 1) == 0 ? -1 : 1);
    Check(a);
}
Console.WriteLine("Find Peak Element passed.");
