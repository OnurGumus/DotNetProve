#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    // Swap the front with its neighbor, then work on the shorter
    // suffix. Observe position k after moving that front by distance.
    [NoThrow, NoOverflow]
    static char Slide(string word, int distance, int k)
    {
        Contract.Requires(0 <= distance && distance < word.Length);
        Contract.Requires(0 <= k && k < word.Length);
        Contract.Ensures(Contract.Result<char>() == word[k < distance ? k + 1 : k == distance ? 0 : k]);
        if (distance == 0) return word[k];
        if (k == 0) return word[1];
        return Slide(word.Remove(1, 1), distance - 1, k - 1);
    }

    static string AfterBan(string seats, int target) =>
        seats.Remove(target, 1).Substring(1) + seats.Substring(0, 1);

    /// <summary>Banning the earlier opponent only moves an opposing turn later.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool BanExchange(string seats, int early, int late, int k)
    {
        Prove.Assume(2 <= seats.Length && seats.Length <= 10000);
        Prove.Assume(1 <= early && early <= late && late < seats.Length);
        Prove.Assume(seats[early] != seats[0] && seats[early] == seats[late]);
        Prove.Assume(0 <= k && k < seats.Length - 1);
        string earlier = AfterBan(seats, early);
        string later = AfterBan(seats, late);
        // Only the seats strictly between the two targets are crossed.
        int start = early - 1;
        return earlier.Length == seats.Length - 1 && later.Length == earlier.Length &&
            (early == late ? earlier[k] == later[k] :
                later[start] == seats[early] &&
                earlier[k] == (k < start ? later[k] : Slide(later.Substring(start), late - early - 1, k - start)));
    }

    [Deterministic, NoThrow, NoOverflow]
    static bool QueueWinner(string seats)
    {
        Contract.Requires(1 <= seats.Length && seats.Length <= 10000);
        Contract.Requires(Contract.ForAll(0, seats.Length, i => seats[i] == 'R' || seats[i] == 'D'));
        string name = new Solution().PredictPartyVictory(seats);
        Contract.Assert(name == "Radiant" || name == "Dire");
        return name == "Radiant";
    }

    [Prove, NoThrow, NoOverflow]
    static bool WinningStrategy(string seats, int[] choices)
    {
        Prove.Assume(1 <= seats.Length && seats.Length <= 10000);
        Prove.Assume(choices.Length >= seats.Length - 1);
        Prove.Assume(Contract.ForAll(0, seats.Length, i => seats[i] == 'R' || seats[i] == 'D'));
        Agreement(seats);
        bool winner = QueueWinner(seats);
        return Play(seats, winner, choices) == winner;
    }

    [Prove, NoThrow, NoOverflow]
    static void Agreement(string seats)
    {
        Contract.Requires(1 <= seats.Length && seats.Length <= 10000);
        Contract.Requires(Contract.ForAll(0, seats.Length, i => seats[i] == 'R' || seats[i] == 'D'));
        Contract.Ensures(QueueWinner(seats) == RadiantWins(seats));

        int first = FirstOpponent(seats);
        if (first >= 0)
        {
            string next = AfterBan(seats, first);
            // Expose the two queue executions for the induction step.
            _ = QueueWinner(next);
            Agreement(next);
        }
    }

    // The chosen party always bans the first opponent. The other side can
    // specify any legal target at each remaining length.
    [NoThrow, NoOverflow]
    static bool Play(string seats, bool party, int[] choices)
    {
        Contract.Requires(1 <= seats.Length && seats.Length <= 10000);
        Contract.Requires(choices.Length >= seats.Length - 1);
        Contract.Requires(Contract.ForAll(0, seats.Length, i => seats[i] == 'R' || seats[i] == 'D'));
        Contract.Ensures(RadiantWins(seats) != party || Contract.Result<bool>() == party);

        int first = FirstOpponent(seats);
        bool actor = seats[0] == 'R';
        if (first < 0) return actor;

        int pick = choices[seats.Length - 2];
        int target = actor != party && pick > 0 && pick < seats.Length && seats[pick] != seats[0] ? pick : first;
        string next = AfterBan(seats, target);
        if (target != first)
            Delay(next, AfterBan(seats, first), first - 1, target - 2);
        return Play(next, party, choices);
    }

    // Both parties can replace a winning ban by any earlier legal ban.
    [Prove, NoThrow, NoOverflow]
    static bool EarlierBan(string seats, int early, int late)
    {
        Prove.Assume(3 <= seats.Length && seats.Length <= 10000);
        Prove.Assume(1 <= early && early < late && late < seats.Length);
        Prove.Assume(Contract.ForAll(0, seats.Length, i => seats[i] == 'R' || seats[i] == 'D'));
        Prove.Assume(seats[early] != seats[0] && seats[late] != seats[0]);
        string old = AfterBan(seats, late), improved = AfterBan(seats, early);
        Delay(old, improved, early - 1, late - 2);
        bool actor = seats[0] == 'R';
        return RadiantWins(old) != actor || RadiantWins(improved) == actor;
    }

    static int FirstOpponent(string seats) => seats.IndexOf(seats[0] == 'R' ? 'D' : 'R');

    [Deterministic, NoThrow, NoOverflow]
    static bool RadiantWins(string seats)
    {
        Contract.Requires(1 <= seats.Length && seats.Length <= 10000);
        int target = FirstOpponent(seats);
        return target < 0 ? seats[0] == 'R' : RadiantWins(AfterBan(seats, target));
    }

    // Change any subset of D turns to R. Stop once D wins the original
    // game or R wins the improved one. Either rules out a lost R win.
    [Prove, NoThrow, NoOverflow]
    static void MoreAllies(string old, string improved)
    {
        Prove.Decreases(old.Length);
        Contract.Requires(1 <= old.Length && old.Length <= 10000 && improved.Length == old.Length);
        Contract.Requires(Contract.ForAll(0, old.Length, i =>
            old[i] == 'D' && improved[i] == 'D' ||
            old[i] == 'R' && improved[i] == 'R' ||
            old[i] == 'D' && improved[i] == 'R'));
        Contract.Ensures(!RadiantWins(old) || RadiantWins(improved));
        int a = FirstOpponent(old), b = FirstOpponent(improved);
        if (a >= 0 && b >= 0) MoreAllies(AfterBan(old, a), AfterBan(improved, b));
    }

    // Move one R forward by a single turn. The same two senators
    // stay adjacent until one of them acts or is banned.
    [Prove, NoThrow, NoOverflow]
    static void EarlierAlly(string old, string improved, int pair)
    {
        Prove.Decreases(old.Length);
        Contract.Requires(2 <= old.Length && old.Length <= 10000 && improved.Length == old.Length);
        Contract.Requires(0 <= pair && pair < old.Length - 1);
        Contract.Requires(old[pair] == 'D' && old[pair + 1] == 'R');
        Contract.Requires(improved[pair] == 'R' && improved[pair + 1] == 'D');
        Contract.Requires(Contract.ForAll(0, old.Length, i =>
            i == pair || i == pair + 1 || (old[i] == 'R' || old[i] == 'D') && improved[i] == old[i]));
        Contract.Ensures(!RadiantWins(old) || RadiantWins(improved));
        int a = FirstOpponent(old), b = FirstOpponent(improved);
        string x = AfterBan(old, a), y = AfterBan(improved, b);
        if (pair == 0 || a >= pair) MoreAllies(x, y);
        else EarlierAlly(x, y, pair - 2);
    }

    // In both words the other seats keep their order. Follow the
    // delayed turn one position at a time, for either party.
    [Prove, NoThrow, NoOverflow]
    static void Delay(string old, string improved, int first, int last)
    {
        Prove.Decreases((long)last - first);
        Contract.Requires(1 <= old.Length && old.Length <= 10000 && improved.Length == old.Length);
        Contract.Requires(0 <= first && first <= last && last < old.Length);
        Contract.Requires(Contract.ForAll(0, old.Length, i => old[i] == 'R' || old[i] == 'D'));
        Contract.Requires(improved[last] == old[first]);
        Contract.Requires(Contract.ForAll(0, old.Length, i => i == last ||
            improved[i] == old[i < first || i > last ? i : i + 1]));
        Contract.Ensures(RadiantWins(old) == (old[first] == 'R') ||
                         RadiantWins(improved) != (old[first] == 'R'));

        if (first == last)
        {
            if (old[first] == 'D') MoreAllies(old, improved);
            else MoreAllies(improved, old);
        }
        else
        {
            if (old[first] == old[first + 1]) Delay(old, improved, first + 1, last);
            else
            {
                string next = old.Substring(0, first) + (old[first] == 'D' ? "RD" : "DR") + old.Substring(first + 2);
                if (old[first] == 'D') EarlierAlly(old, next, first);
                else EarlierAlly(next, old, first);
                Delay(next, improved, first + 1, last);
            }
        }
    }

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
