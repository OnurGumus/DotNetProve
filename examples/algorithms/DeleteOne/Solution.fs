namespace LeetCode.DeleteOne

/// A legal interval contains at most one zero before deletion.
type Solution() =
    /// The distance between inclusive endpoints already subtracts the required deletion.
    member _.LongestSubarray(nums: int[]) =
        let mutable left = 0
        let mutable previous = -1
        let mutable best = 0
        let mutable right = 0
        while right < nums.Length do
            if nums[right] = 0 then
                left <- previous + 1
                previous <- right
            if right - left >= best then best <- right - left
            right <- right + 1
        best
