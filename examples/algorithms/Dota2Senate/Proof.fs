module LeetCode.Dota2Senate.Proof

open System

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
