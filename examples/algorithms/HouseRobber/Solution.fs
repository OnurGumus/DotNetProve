namespace LeetCode.HouseRobber

open System

/// Keep the optimum for the last two prefixes of the street.
type Solution() =
    /// Taking this house excludes its immediate neighbor. Skipping it keeps the previous optimum.
    member _.Rob(nums: int[]) =
        let mutable previous = 0
        let mutable best = 0
        let mutable i = 0
        while i < nums.Length do
            let next = Math.Max(best, previous + nums[i])
            previous <- best
            best <- next
            i <- i + 1
        best
