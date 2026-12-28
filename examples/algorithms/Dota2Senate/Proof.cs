#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    // Model the live order with consecutive tickets. A turn removes
    // the first member of each party. Only the actor joins the back.
    static bool FirstPartyWins(string seats)
    {
        var first = new Queue<int>();
        var second = new Queue<int>();
        for (int i = 0; i < seats.Length; i++)
            (seats[i] == 'R' ? first : second).Enqueue(i);
        while (first.Count > 0 && second.Count > 0)
        {
            int ticket = seats.Length + (seats.Length - first.Count - second.Count);
            int x = first.Dequeue(), y = second.Dequeue();
            if (y < x) second.Enqueue(ticket);
            else first.Enqueue(ticket);
        }
        return second.Count == 0;
    }

    /// <summary>Every seating agrees with removing the first opponent and rotating the actor.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool TurnOrder(string seats)
    {
        Prove.Assume(1 <= seats.Length && seats.Length <= 10000);
        Prove.Assume(Contract.ForAll(0, seats.Length, i => seats[i] == 'R' || seats[i] == 'D'));
        bool radiant = FirstPartyWins(seats);
        return new Solution().PredictPartyVictory(seats) == (radiant ? "Radiant" : "Dire");
    }

    /// <summary>The simulation terminates safely and names a party that held a seat.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool SurvivingParty(string seats)
    {
        Prove.Assume(1 <= seats.Length && seats.Length <= 10000);
        Prove.Assume(Contract.ForAll(0, seats.Length, i => seats[i] == 'R' || seats[i] == 'D'));
        string result = new Solution().PredictPartyVictory(seats);
        return result == "Radiant" && Contract.Exists(0, seats.Length, i => seats[i] == 'R') ||
            result == "Dire" && Contract.Exists(0, seats.Length, i => seats[i] == 'D');
    }

    /// <summary>A party with the first half of the turns can ban every opponent before they act.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool OpeningBloc(string seats)
    {
        Prove.Assume(1 <= seats.Length && seats.Length <= 10000);
        Prove.Assume(Contract.ForAll(0, seats.Length, i =>
            (seats[i] == 'R' || seats[i] == 'D') && (i >= seats.Length - i || seats[i] == seats[0])));
        return new Solution().PredictPartyVictory(seats) == (seats[0] == 'R' ? "Radiant" : "Dire");
    }

    /// <summary>Through four seats, a majority wins and the first seat breaks ties.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool SmallSenate(string seats)
    {
        Prove.Assume(1 <= seats.Length && seats.Length <= 4);
        int votes = 0;
        for (int i = 0; i < seats.Length; i++)
        {
            Prove.Assume(seats[i] == 'R' || seats[i] == 'D');
            votes += seats[i] == 'R' ? 1 : -1;
        }
        bool radiant = votes > 0 || votes == 0 && seats[0] == 'R';
        return new Solution().PredictPartyVictory(seats) == (radiant ? "Radiant" : "Dire");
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
