namespace LeetCode.MaxScore

open System
open System.Collections.Generic

/// LeetCode 2542. Sweep possible minimum values downward and retain the largest k contributions.
type Solution() =
    /// Removing the least contribution maximizes the sum of the remaining choices.
    static member internal Trim(sum: int64, minimum: int) = sum - int64 minimum

    /// The second array supplies descending thresholds. The heap stores first-array values.
    member _.MaxScore(nums1: int[], nums2: int[], k: int) =
        let top = PriorityQueue<int, int>()
        let mutable sum = 0L
        let mutable best = 0L
        let order = Array.init nums1.Length id |> Array.sortByDescending (fun i -> nums2[i])
        for i in order do
            top.Enqueue(nums1[i], nums1[i])
            sum <- sum + int64 nums1[i]
            if top.Count > k then sum <- Solution.Trim(sum, top.Dequeue())
            if top.Count = k then best <- max best (sum * int64 nums2[i])
        best
