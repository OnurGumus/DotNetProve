var words = Enumerable.Range(1,63).Select(i => Convert.ToString(i,2)[1..]).ToArray();
foreach (string a in words)
foreach (string b in words)
{
    int Solve(int i, int j)
    {
        if (i == 0 || j == 0) return i + j;
        if (a[i-1] == b[j-1]) return Solve(i-1,j-1);
        return 1 + Math.Min(Solve(i-1,j-1), Math.Min(Solve(i-1,j), Solve(i,j-1)));
    }
    if (new Solution().MinDistance(a,b) != Solve(a.Length,b.Length)) throw new Exception();
}
if (new Solution().MinDistance(new string('a',500),new string('b',500)) != 500) throw new Exception();
Console.WriteLine("Edit Distance passed.");
