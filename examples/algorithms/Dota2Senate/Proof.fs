module LeetCode.Dota2Senate.Proof

open System

/// Return the party that can force a win against every legal ban.
[<Prove; NoThrow; NoOverflow>]
let WinningParty (seats: string) =
    Prove.Assume(Prove.TwoPartySeats(seats, 10000))
    Prove.OptimalParty(seats, Solution().PredictPartyVictory(seats))

/// The earliest senator keeps their seat and returns after every pending turn within the round.
[<Prove; NoThrow; NoOverflow>]
let NextRound (r: int) (d: int) (n: int) (pending: int) =
    Prove.Assume(1 <= n && n <= 10000)
    Prove.Assume(0 <= r && r <= 100000000 && 0 <= d && d <= 100000000)
    Prove.Assume(r <> d && r - d < n && d - r < n)
    Prove.Assume(r <= pending && d <= pending && pending - r < n && pending - d < n)
    Solution.Next(r, d, n) > pending &&
        (r > d || Solution.Next(r, d, n) - n = r) &&
        (d > r || Solution.Next(r, d, n) - n = d)

/// Every surviving turn, even one before the banned senator, precedes the winner by less than a round.
[<Prove; NoThrow; NoOverflow>]
let LiveWindow (r: int) (d: int) (n: int) (pending: int) =
    Prove.Assume(1 <= n && n <= 10000)
    Prove.Assume(0 <= r && r <= 100000000 && 0 <= d && d <= 100000000)
    Prove.Assume(r <> d && r - d < n && d - r < n)
    Prove.Assume(0 <= pending && pending <= 100000000 && pending <> d && pending <> r)
    Prove.Assume(pending > r || pending > d)
    Prove.Assume(pending - r < n && pending - d < n)
    let radiant = Solution.RadiantActs(r, d)
    let winner = (if radiant then r else d)
    let next = Solution.Next(r, d, n)
    winner < pending && next = winner + n &&
        pending < next && next - pending < n
