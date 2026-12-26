namespace LeetCode.ProductExceptSelf

/// Fill each slot with the product on its left, then multiply by the product on its right.
type Solution() =
    /// Saving the old product excludes this factor even when it is zero.
    member _.ProductExceptSelf(nums: int[]) =
        let answer = Array.zeroCreate<int> nums.Length
        let mutable prefix = 1
        let mutable i = 0
        while i < nums.Length do
            answer[i] <- prefix
            prefix <- prefix * nums[i]
            i <- i + 1

        let mutable suffix = 1
        let mutable stop = nums.Length
        while stop > 0 do
            stop <- stop - 1
            answer[stop] <- answer[stop] * suffix
            suffix <- suffix * nums[stop]
        answer
