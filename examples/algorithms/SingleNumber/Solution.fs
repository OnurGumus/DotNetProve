namespace LeetCode.SingleNumber

/// LeetCode 136. Fold the array with XOR so duplicate bits cancel.
type Solution() =
    /// XOR acts independently on each bit, including the sign bit.
    member _.SingleNumber(nums: int[]) =
        let mutable unique = 0
        let mutable i = 0
        while i < nums.Length do
            unique <- unique ^^^ nums[i]
            i <- i + 1
        unique
