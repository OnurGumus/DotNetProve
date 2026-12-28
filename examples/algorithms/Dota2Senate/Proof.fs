module LeetCode.Dota2Senate.Proof

open System
open System.Diagnostics.Contracts
open System.Collections.Generic

// Issue the next unused ticket to the actor. All other survivors
// keep their relative positions, regardless of the round number.
let private firstPartyWins (seats: string) =
    let first, second = Queue<int>(), Queue<int>()
    for i in 0 .. seats.Length - 1 do
        (if seats[i] = 'R' then first else second).Enqueue i
    while first.Count > 0 && second.Count > 0 do
        let ticket = seats.Length + (seats.Length - first.Count - second.Count)
        let x, y = first.Dequeue(), second.Dequeue()
        if y < x then second.Enqueue ticket
        else first.Enqueue ticket
    second.Count = 0

/// Every seating agrees with removing the first opponent and rotating the actor.
[<Prove; NoThrow; NoOverflow>]
let TurnOrder (seats: string) =
    Prove.Assume(1 <= seats.Length && seats.Length <= 10000)
    Prove.Assume(Contract.ForAll(0, seats.Length, fun i -> seats[i] = 'R' || seats[i] = 'D'))
    let radiant = firstPartyWins seats
    Solution().PredictPartyVictory(seats) = (if radiant then "Radiant" else "Dire")

/// The simulation terminates safely and names a party that held a seat.
[<Prove; NoThrow; NoOverflow>]
let SurvivingParty (seats: string) =
    Prove.Assume(1 <= seats.Length && seats.Length <= 10000)
    Prove.Assume(Contract.ForAll(0, seats.Length, fun i -> seats[i] = 'R' || seats[i] = 'D'))
    let result = Solution().PredictPartyVictory(seats)
    (result = "Radiant" && Contract.Exists(0, seats.Length, fun i -> seats[i] = 'R')) ||
        (result = "Dire" && Contract.Exists(0, seats.Length, fun i -> seats[i] = 'D'))

/// A party with the first half of the turns can ban every opponent before they act.
[<Prove; NoThrow; NoOverflow>]
let OpeningBloc (seats: string) =
    Prove.Assume(1 <= seats.Length && seats.Length <= 10000)
    Prove.Assume(Contract.ForAll(0, seats.Length, fun i ->
        (seats[i] = 'R' || seats[i] = 'D') && (i >= seats.Length - i || seats[i] = seats[0])))
    Solution().PredictPartyVictory(seats) = (if seats[0] = 'R' then "Radiant" else "Dire")

/// Through four seats, a majority wins and the first seat breaks ties.
[<Prove; NoThrow; NoOverflow>]
let SmallSenate (seats: string) =
    Prove.Assume(1 <= seats.Length && seats.Length <= 4)
    let mutable votes = 0
    for i in 0 .. seats.Length - 1 do
        Prove.Assume(seats[i] = 'R' || seats[i] = 'D')
        votes <- votes + (if seats[i] = 'R' then 1 else -1)
    let radiant = votes > 0 || (votes = 0 && seats[0] = 'R')
    Solution().PredictPartyVictory(seats) = (if radiant then "Radiant" else "Dire")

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
