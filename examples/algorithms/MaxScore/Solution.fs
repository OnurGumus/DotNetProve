namespace LeetCode.MaxScore

open System
open System.Collections.Generic

/// LeetCode 2542. Sweep possible minimum values downward and retain the largest k contributions.
type Solution() =
    /// A full heap supplies a feasible lower bound at this threshold.
    static member internal Record(best: int64, sum: int64, threshold: int) =
        max best (sum * int64 threshold)

    /// Removing the least contribution maximizes the sum of the remaining choices.
    static member internal Trim(sum: int64, minimum: int) = sum - int64 minimum

    /// The second array supplies descending thresholds. The heap stores first-array values.
    static member internal Sweep(nums1: int[], nums2: int[], k: int) =
        let top = PriorityQueue<int, int>()
        let mutable sum = 0L
        let mutable best = 0L
        let mutable i = 0
        while i < nums1.Length do
            top.Enqueue(nums1[i], nums1[i])
            sum <- sum + int64 nums1[i]
            if top.Count > k then
                let removed = top.Dequeue()
                sum <- Solution.Trim(sum, removed)
            if top.Count = k then best <- Solution.Record(best, sum, nums2[i])
            i <- i + 1
        best

    /// Sort copies together so the original pairing survives ties and aliases.
    member _.MaxScore(nums1: int[], nums2: int[], k: int) =
        let values, thresholds = Array.copy nums1, Array.copy nums2
        Array.Sort(thresholds, values)
        Array.Reverse thresholds
        Array.Reverse values
        Solution.Sweep(values, thresholds, k)
