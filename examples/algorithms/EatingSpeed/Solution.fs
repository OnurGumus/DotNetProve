namespace LeetCode.EatingSpeed

open System

/// LeetCode 875. Search for the smallest speed that meets the deadline.
type Solution() =
    /// One extra hour covers the first banana and the last partial batch.
    static member internal Hours(pile: int, speed: int) = 1 + (pile - 1) / speed

    static member internal MeetsDeadline(time: int64, h: int) = time <= int64 h

    /// Any speed above a feasible one is feasible too.
#if PROOF
    member _.MinEatingSpeed(piles: int[], h: int, rate: int, elapsed: int64[]) =
#else
    member _.MinEatingSpeed(piles: int[], h: int) =
#endif
        let maximum = 1000000000
        let mutable lo = 1
        let mutable hi = maximum
        while lo < hi do
#if PROOF
            Prove.Invariant(1 <= lo && lo <= hi && hi <= maximum)
            Prove.Invariant(elapsed[piles.Length] > int64 h || lo <= rate)
            Prove.Invariant(rate >= maximum || elapsed[piles.Length] <= int64 h || rate < hi)
            Prove.Decreases(int64 hi - int64 lo)
#endif
            let mid = lo + (hi - lo) / 2
            let mutable time = 0L
            let mutable i = 0
            while i < piles.Length do
#if PROOF
                Prove.Invariant(0 <= i && i <= piles.Length)
                Prove.Invariant(0L <= time && time <= 1073741824L * int64 i)
                Prove.Invariant(mid < rate || time <= elapsed[i])
                Prove.Invariant(mid > rate || time >= elapsed[i])
                Prove.Decreases(int64 (piles.Length - i))
                System.Diagnostics.Contracts.Contract.Assert(
                    (elapsed[i + 1] = elapsed[i] + int64 (1 + (piles[i] - 1) / rate)))
#endif
                time <- time + int64 (Solution.Hours(piles[i], mid))
                i <- i + 1
            if Solution.MeetsDeadline(time, h) then hi <- mid else lo <- mid + 1
        lo
