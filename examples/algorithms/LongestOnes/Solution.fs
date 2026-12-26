namespace LeetCode.LongestOnes

/// Keep the record width even when the current window exceeds the budget.
type Solution() =
    /// Sliding once preserves the width. Only affordable windows can grow it.
    member _.LongestOnes(nums: int[], k: int) =
        let mutable left = 0
        let mutable zeroes = 0
        let mutable right = 0
        while right < nums.Length do
            if nums[right] = 0 then zeroes <- zeroes + 1
            if zeroes > k then
                if nums[left] = 0 then zeroes <- zeroes - 1
                left <- left + 1
            right <- right + 1
        nums.Length - left
