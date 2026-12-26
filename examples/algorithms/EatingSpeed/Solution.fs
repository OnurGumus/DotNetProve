namespace LeetCode.EatingSpeed

open System

/// LeetCode 875. Search for the smallest speed that meets the deadline.
type Solution() =
    /// One extra hour covers the first banana and the last partial batch.
    static member internal Hours(pile: int, speed: int) = 1 + (pile - 1) / speed

    /// Any speed above a feasible one is feasible too.
    member _.MinEatingSpeed(piles: int[], h: int) =
        let mutable lo = 1
        let mutable hi = Array.max piles
        while lo < hi do
            let mid = lo + (hi - lo) / 2
            let time = piles |> Array.sumBy (fun p -> int64 (Solution.Hours(p, mid)))
            if time <= int64 h then hi <- mid else lo <- mid + 1
        lo
