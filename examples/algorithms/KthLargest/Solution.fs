namespace LeetCode.KthLargest

open Microsoft.FSharp.Core.Operators.Checked

/// LeetCode 215. Binary search the answer by counting how many entries clear each threshold.
type Solution() =
    /// Count occurrences, so duplicates on the boundary participate individually.
    static member internal Above(nums: int[], limit: int) =
        let mutable count = 0
        let mutable i = 0
        while i < nums.Length do
            if nums[i] > limit then count <- count + 1
            i <- i + 1
        count

    /// Find the largest integer reached by at least k input values.
    member _.FindKthLargest(nums: int[], k: int) =
        let mutable low = -10000
        let mutable high = 10001
        while high - low > 1 do
            let mid = low + (high - low) / 2
            if Solution.Above(nums, mid - 1) >= k then low <- mid
            else high <- mid
        low
