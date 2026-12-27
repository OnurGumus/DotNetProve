#if PROOF
static class Proof
{
    /// <summary>Return the party that can force a win against every legal ban.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool WinningParty(string seats)
    {
        Prove.Assume(Prove.TwoPartySeats(seats, 10000));
        return Prove.OptimalParty(seats, new Solution().PredictPartyVictory(seats));
    }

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

    /// <summary>Every surviving turn, even one before the banned senator, precedes the winner by less than a round.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool LiveWindow(int r, int d, int n, int pending)
    {
        Prove.Assume(1 <= n && n <= 10000);
        Prove.Assume(0 <= r && r <= 100000000 && 0 <= d && d <= 100000000);
        Prove.Assume(r != d && r - d < n && d - r < n);
        Prove.Assume(0 <= pending && pending <= 100000000 && pending != d && pending != r);
        Prove.Assume(pending > r || pending > d);
        Prove.Assume(pending - r < n && pending - d < n);
        bool radiant = Solution.RadiantActs(r, d);
        int winner = (radiant ? r : d);
        int next = Solution.Next(r, d, n);
        return winner < pending && next == winner + n &&
            pending < next && next - pending < n;
    }
}
#endif
