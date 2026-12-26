foreach (int n in new[] { 0, 1, 2, 7, 32, 65536, 100000 })
{
    var a = new Solution().CountBits(n);
    if (a.Length != n+1) throw new Exception();
    for (int i = 0; i <= n; i++)
        if (a[i] != System.Numerics.BitOperations.PopCount((uint)i)) throw new Exception();
}
Console.WriteLine("Counting Bits passed.");
