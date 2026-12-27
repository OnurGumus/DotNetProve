for (int m = 1; m <= 100; m++)
for (int n = 1; n <= 100; n++)
{
    System.Numerics.BigInteger choose = 1;
    for (int i = 1; i < m; i++) choose = choose * (n-1+i) / i;
    if (choose <= 2000000000 && new Solution().UniquePaths(m,n) != choose) throw new Exception();
}
Console.WriteLine("Unique Paths passed.");
