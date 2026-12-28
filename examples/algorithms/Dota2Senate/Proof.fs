module LeetCode.Dota2Senate.Proof

open System
open System.Diagnostics.Contracts
open System.Collections.Generic

// Swap the front with its neighbor, then follow position k in the
// shorter suffix until the front has moved by distance.
[<NoThrow; NoOverflow>]
let rec private slide (word: string) distance k : char =
    Contract.Requires(0 <= distance && distance < word.Length)
    Contract.Requires(0 <= k && k < word.Length)
    Contract.Ensures(k >= distance || Contract.Result<char>() = word[k + 1])
    Contract.Ensures(k <> distance || Contract.Result<char>() = word[0])
    Contract.Ensures(k <= distance || Contract.Result<char>() = word[k])
    if distance = 0 then word[k]
    elif k = 0 then word[1]
    else slide (word.Remove(1, 1)) (distance - 1) (k - 1)

let private afterBan (seats: string) target =
    seats.Remove(target, 1).Substring(1) + seats.Substring(0, 1)

/// Banning the earlier opponent only moves an opposing turn later.
[<Prove; NoThrow; NoOverflow>]
let BanExchange (seats: string) early late k =
    Prove.Assume(2 <= seats.Length && seats.Length <= 10000)
    Prove.Assume(1 <= early && early <= late && late < seats.Length)
    Prove.Assume(seats[early] <> seats[0] && seats[early] = seats[late])
    Prove.Assume(0 <= k && k < seats.Length - 1)
    let earlier, later = afterBan seats early, afterBan seats late
    // Only the seats strictly between the two targets are crossed.
    let start = early - 1
    earlier.Length = seats.Length - 1 && later.Length = earlier.Length &&
        (if early = late then earlier[k] = later[k]
         else later[start] = seats[early] &&
              earlier[k] = (if k < start then later[k] else slide (later.Substring(start)) (late - early - 1) (k - start)))

let private firstOpponent (seats: string) = seats.IndexOf(if seats[0] = 'R' then 'D' else 'R')

[<Deterministic; NoThrow; NoOverflow>]
let rec private radiantWins (seats: string) =
    Contract.Requires(1 <= seats.Length && seats.Length <= 10000)
    let target = firstOpponent seats
    if target < 0 then seats[0] = 'R' else radiantWins (afterBan seats target)

// Change any subset of D turns to R. Stop once D wins the original
// game or R wins the improved one. Either rules out a lost R win.
[<Prove; NoThrow; NoOverflow>]
let rec MoreAllies (original: string) (improved: string) =
    Prove.Decreases(int64 original.Length)
    Contract.Requires(1 <= original.Length && original.Length <= 10000 && improved.Length = original.Length)
    Contract.Requires(Contract.ForAll(0, original.Length, fun i ->
        original[i] = 'D' && improved[i] = 'D' ||
        original[i] = 'R' && improved[i] = 'R' ||
        original[i] = 'D' && improved[i] = 'R'))
    Contract.Ensures(not (radiantWins original) || radiantWins improved)
    let a, b = firstOpponent original, firstOpponent improved
    if a >= 0 && b >= 0 then MoreAllies (afterBan original a) (afterBan improved b)

// A swap behind the actor persists until the pair acts or loses a turn.
[<Prove; NoThrow; NoOverflow>]
let rec EarlierAlly (original: string) (improved: string) pair =
    Prove.Decreases(int64 original.Length)
    Contract.Requires(2 <= original.Length && original.Length <= 10000 && improved.Length = original.Length)
    Contract.Requires(0 <= pair && pair < original.Length - 1)
    Contract.Requires(original[pair] = 'D' && original[pair + 1] = 'R')
    Contract.Requires(improved[pair] = 'R' && improved[pair + 1] = 'D')
    Contract.Requires(Contract.ForAll(0, original.Length, fun i ->
        i = pair || i = pair + 1 || (original[i] = 'R' || original[i] = 'D') && improved[i] = original[i]))
    Contract.Ensures(not (radiantWins original) || radiantWins improved)
    let a, b = firstOpponent original, firstOpponent improved
    let x, y = afterBan original a, afterBan improved b
    if pair = 0 || a >= pair then MoreAllies x y
    else EarlierAlly x y (pair - 2)

// Follow one delayed turn, crossing a single seat at each recursive call.
[<Prove; NoThrow; NoOverflow>]
let rec Delay (original: string) (improved: string) first last =
    Prove.Decreases(int64 last - int64 first)
    Contract.Requires(1 <= original.Length && original.Length <= 10000 && improved.Length = original.Length)
    Contract.Requires(0 <= first && first <= last && last < original.Length)
    Contract.Requires(Contract.ForAll(0, original.Length, fun i -> original[i] = 'R' || original[i] = 'D'))
    Contract.Requires(improved[last] = original[first])
    Contract.Requires(Contract.ForAll(0, original.Length, fun i ->
        i = last ||
        improved[i] = original[if i < first || i > last then i else i + 1]))
    Contract.Ensures(radiantWins original = (original[first] = 'R') ||
                     radiantWins improved <> (original[first] = 'R'))

    if first = last then
        if original[first] = 'D' then MoreAllies original improved
        else MoreAllies improved original
    elif original[first] = original[first + 1] then Delay original improved (first + 1) last
    else
        let swap = if original[first] = 'D' then "RD" else "DR"
        let next = original.Substring(0, first) + swap + original.Substring(first + 2)
        if original[first] = 'D' then EarlierAlly original next first
        else EarlierAlly next original first
        Delay next improved (first + 1) last

// Both parties can replace a winning ban by any earlier legal ban.
[<Prove; NoThrow; NoOverflow>]
let EarlierBan (seats: string) early late =
    Prove.Assume(3 <= seats.Length && seats.Length <= 10000)
    Prove.Assume(1 <= early && early < late && late < seats.Length)
    Prove.Assume(Contract.ForAll(0, seats.Length, fun i -> seats[i] = 'R' || seats[i] = 'D'))
    Prove.Assume(seats[early] <> seats[0] && seats[late] <> seats[0])
    let original, improved = afterBan seats late, afterBan seats early
    Delay original improved (early - 1) (late - 2)
    let actor = seats[0] = 'R'
    radiantWins original <> actor || radiantWins improved = actor

[<Deterministic; NoThrow; NoOverflow>]
let private queueWinner (seats: string) =
    Contract.Requires(1 <= seats.Length && seats.Length <= 10000)
    Contract.Requires(Contract.ForAll(0, seats.Length, fun i -> seats[i] = 'R' || seats[i] = 'D'))
    let name = Solution().PredictPartyVictory(seats)
    Contract.Assert(name = "Radiant" || name = "Dire")
    name = "Radiant"

[<Prove; NoThrow; NoOverflow>]
let rec Agreement (seats: string) =
    Contract.Requires(1 <= seats.Length && seats.Length <= 10000)
    Contract.Requires(Contract.ForAll(0, seats.Length, fun i -> seats[i] = 'R' || seats[i] = 'D'))
    Contract.Ensures(queueWinner seats = radiantWins seats)

    let before = queueWinner seats
    let first = firstOpponent seats
    if first >= 0 then
        let next = afterBan seats first
        Contract.Assert((before = queueWinner next))
        Agreement next

// The chosen party always bans the first opponent. The other side can
// specify any legal target at each remaining length.
[<NoThrow; NoOverflow>]
let rec private play (seats: string) party (choices: int[]) =
    Contract.Requires(1 <= seats.Length && seats.Length <= 10000)
    Contract.Requires(choices.Length >= seats.Length - 1)
    Contract.Requires(Contract.ForAll(0, seats.Length, fun i -> seats[i] = 'R' || seats[i] = 'D'))
    Contract.Ensures(radiantWins seats <> party || Contract.Result<bool>() = party)

    let first = firstOpponent seats
    let actor = seats[0] = 'R'
    if first < 0 then actor
    else
        let pick = choices[seats.Length - 2]
        let target =
            if actor <> party && pick > 0 && pick < seats.Length && seats[pick] <> seats[0] then pick
            else first
        let next = afterBan seats target
        if target <> first then
            Delay next (afterBan seats first) (first - 1) (target - 2)
        play next party choices

[<Prove; NoThrow; NoOverflow>]
let WinningStrategy (seats: string) (choices: int[]) =
    Prove.Assume(1 <= seats.Length && seats.Length <= 10000)
    Prove.Assume(choices.Length >= seats.Length - 1)
    Prove.Assume(Contract.ForAll(0, seats.Length, fun i -> seats[i] = 'R' || seats[i] = 'D'))
    Agreement seats
    let winner = queueWinner seats
    play seats winner choices = winner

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
