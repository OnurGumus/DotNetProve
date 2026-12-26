namespace LeetCode.MoveZeroes

/// Pack nonzero entries in their original order.
type Solution() =
    /// Between write and read every visited slot is already zero.
    member _.MoveZeroes(nums: int[]) =
        let mutable write = 0
        let mutable read = 0
        while read < nums.Length do
            if nums[read] <> 0 then
                if write <> read then
                    nums[write] <- nums[read]
                    nums[read] <- 0
                write <- write + 1
            read <- read + 1
