#if PROOF
static class Proof
{
    /// <summary>The earliest senator keeps their seat and returns after every pending turn within the round.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool NextRound(int r, int d, int n, int pending)
    {
        Prove.Assume(1 <= n && n <= 10000);
        Prove.Assume(0 <= r && r <= 100000000 && 0 <= d && d <= 100000000);
        Prove.Assume(r != d && r - d < n && d - r < n);
        Prove.Assume(r <= pending && d <= pending && pending - r < n && pending - d < n);
        return Solution.Next(r, d, n) > pending &&
            (r > d || Solution.Next(r, d, n) - n == r) &&
            (d > r || Solution.Next(r, d, n) - n == d);
    }
}
#endif
