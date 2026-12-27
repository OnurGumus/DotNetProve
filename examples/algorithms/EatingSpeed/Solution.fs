namespace LeetCode.EatingSpeed

open System

/// LeetCode 875. Search for the smallest speed that meets the deadline.
type Solution() =
    /// One extra hour covers the first banana and the last partial batch.
    static member internal Hours(pile: int, speed: int) = 1 + (pile - 1) / speed

    static member internal MeetsDeadline(time: int64, h: int) = time <= int64 h

    /// Any speed above a feasible one is feasible too.
    member _.MinEatingSpeed(piles: int[], h: int) =
        let maximum = 1000000000
        let mutable lo = 1
        let mutable hi = maximum
        while lo < hi do
            let mid = lo + (hi - lo) / 2
            let mutable time = 0L
            let mutable i = 0
            while i < piles.Length do
                time <- time + int64 (Solution.Hours(piles[i], mid))
                i <- i + 1
            if Solution.MeetsDeadline(time, h) then hi <- mid else lo <- mid + 1
        lo
