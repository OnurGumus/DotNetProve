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
    let speed = Solution().MinEatingSpeed(piles, h)
    1 <= speed && speed <= maximum &&
        (speed <= rate) = (rate >= maximum || elapsed[n] <= int64 h)

[<LoopProof("MinEatingSpeed#1")>]
let MinEatingSpeedLoop1 (lo: int) (hi: int) (rate: int) (h: int) (piles: int[]) (elapsed: int64[]) =
    Prove.Invariant(1 <= lo && lo <= hi && hi <= 1000000000)
    Prove.Invariant(elapsed[piles.Length] > int64 h || lo <= rate)
    Prove.Invariant(rate >= 1000000000 || elapsed[piles.Length] <= int64 h || rate < hi)
    int64 hi - int64 lo

[<LoopProof("MinEatingSpeed#2")>]
let MinEatingSpeedLoop2 (i: int) (time: int64) (mid: int) (piles: int[]) (rate: int) (elapsed: int64[]) =
    Prove.Invariant(0 <= i && i <= piles.Length)
    Prove.Invariant(i = piles.Length || elapsed[i + 1] = elapsed[i] + int64 (1 + (piles[i] - 1) / rate))
    Prove.Invariant(0L <= time && time <= 1073741824L * int64 i)
    Prove.Invariant(mid < rate || time <= elapsed[i])
    Prove.Invariant(mid > rate || time >= elapsed[i])
    int64 (piles.Length - i)
