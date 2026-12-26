var words = Enumerable.Range(1,63).Select(i => Convert.ToString(i,2)[1..]).ToArray();
foreach (string a in words)
foreach (string b in words)
{
    int Solve(int i, int j)
    {
        if (i == 0 || j == 0) return 0;
        if (a[i-1] == b[j-1]) return Solve(i-1,j-1) + 1;
        return Math.Max(Solve(i-1,j), Solve(i,j-1));
    }
    if (new Solution().LongestCommonSubsequence(a,b) != Solve(a.Length,b.Length)) throw new Exception();
}
if (new Solution().LongestCommonSubsequence(new string('a',1000),new string('b',1000)) != 0) throw new Exception();
Console.WriteLine("Longest Common Subsequence passed.");
