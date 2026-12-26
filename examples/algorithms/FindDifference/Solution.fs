namespace LeetCode.FindDifference

open System
open System.Collections.Generic

/// Represent the interval from -1000 through 1000 by 2001 flags.
type Solution() =
    static member private Mark(nums: int[]) =
        let seen = Array.zeroCreate<bool> 2001
        let mutable i = 0
        while i < nums.Length do
            seen[nums[i] + 1000] <- true
            i <- i + 1
        seen

    /// Visiting each flag once emits the qualifying values in strictly increasing order.
    static member private Only(keep: bool[], exclude: bool[]) =
        let buffer = Array.zeroCreate<int> 2001
        let mutable count = 0
        let mutable i = 0
        while i < 2001 do
            if keep[i] && not exclude[i] then
                buffer[count] <- i - 1000
                count <- count + 1
            i <- i + 1
        let row = Array.zeroCreate<int> count
        Array.Copy(buffer, row, count)
        row

    /// Swapping the tables gives the other direction of the set difference.
    member _.FindDifference(nums1: int[], nums2: int[]) : IList<IList<int>> =
        let a = Solution.Mark(nums1)
        let b = Solution.Mark(nums2)
        let left = Solution.Only(a, b)
        let right = Solution.Only(b, a)
        [| left :> IList<int>; right :> IList<int> |] :> IList<IList<int>>
