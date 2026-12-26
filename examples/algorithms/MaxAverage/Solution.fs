namespace LeetCode.MaxAverage

/// Compare integer window sums before dividing once at the end.
type Solution() =
    /// A partial window cannot win, even when every full sum is negative.
    member _.FindMaxAverage(nums: int[], k: int) =
        let mutable total = 0
        let mutable best = System.Int32.MinValue
        let mutable i = 0
        while i < nums.Length do
            let outgoing = if i >= k then nums[i-k] else 0
            total <- total + (nums[i] - outgoing)
            if i + 1 >= k && total > best then best <- total
            i <- i + 1
        float best / float k
