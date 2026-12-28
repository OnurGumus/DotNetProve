module LeetCode.EatingSpeed.Proof

open System.Diagnostics.Contracts

/// Subtracting one handles exact multiples and charges at least one hour per positive pile.
[<Prove; NoThrow; NoOverflow>]
let WholeHours (pile: int) (speed: int) =
    Prove.Assume(1 <= pile && pile <= 1000000000)
    Prove.Assume(1 <= speed && speed <= 1000000000)
    let hours = Solution.Hours(pile, speed)
    1 <= hours && hours <= pile &&
        ((hours = 1) = (pile <= speed)) &&
        (speed <> 1 || hours = pile) &&
        hours = (pile - 1) / speed + 1

/// A pile finished in the last available hour still meets the deadline.
[<Prove; NoThrow; NoOverflow>]
let DeadlineBoundary (time: int64) (h: int) =
    Prove.Assume(1L <= time && time <= 10000000000000L)
    Prove.Assume(1 <= h && h <= 1000000000)
    Solution.MeetsDeadline(time, h) = (time < int64 h + 1L)

/// Compare the answer with every legal candidate, including the universal upper bound.
[<Prove; NoThrow; NoOverflow>]
let FirstFeasibleRate (piles: int[]) (h: int) (rate: int) (elapsed: int64[]) =
    let n = piles.Length
    Prove.Assume(1 <= n && n <= 10000 && n <= h && h <= 1000000000)
    Prove.Assume(Contract.ForAll(0, n, fun i -> 1 <= piles[i] && piles[i] <= 1000000000))
    Prove.Assume(1 <= rate && rate <= 1000000000)
    Prove.Assume(elapsed.Length = n + 1 && elapsed[0] = 0L)
    Prove.Assume(Contract.ForAll(0, n + 1, fun i -> 0L <= elapsed[i] && elapsed[i] <= 10000000000000L))
    Prove.Assume(Contract.ForAll(0, n, fun i ->
        elapsed[i + 1] = elapsed[i] + int64 (1 + (piles[i] - 1) / rate)))
    let maximum = 1000000000
    // At the maximum rate every prefix takes one hour per pile.
    let mutable j = 0
    while j < n do
        Prove.Invariant(0 <= j && j <= n)
        Prove.Invariant(rate < maximum || elapsed[j] = int64 j)
        Prove.Decreases(int64 n - int64 j)
        j <- j + 1
    let speed = Solution().MinEatingSpeed(piles, h)
    1 <= speed && speed <= maximum &&
        (speed <= rate) = (elapsed[n] <= int64 h)
