namespace LeetCode.PivotIndex

/// Transfer each element from the right sum to the left sum.
type Solution() =
    /// Compare between transfers so neither side includes the pivot itself.
    member _.PivotIndex(nums: int[]) =
        let mutable right = 0
        let mutable j = 0
        while j < nums.Length do
            right <- right + nums[j]
            j <- j + 1
        let mutable left = 0
        let mutable result = -1
        let mutable i = 0
        while result < 0 && i < nums.Length do
            right <- right - nums[i]
            if left = right then result <- i
            left <- left + nums[i]
            i <- i + 1
        result
