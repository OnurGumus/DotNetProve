namespace LeetCode.MaxScore

open System
open System.Collections.Generic

/// LeetCode 2542. Sweep possible minimum values downward and retain the largest k contributions.
type Solution() =
    /// A full heap supplies a feasible lower bound at this threshold.
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    static member internal Record(best: int64, sum: int64, threshold: int) =
        max best (sum * int64 threshold)

    /// Removing the least contribution maximizes the sum of the remaining choices.
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    static member internal Trim(sum: int64, minimum: int) = sum - int64 minimum

    /// The second array supplies descending thresholds. The heap stores first-array values.
    member _.MaxScore(nums1: int[], nums2: int[], k: int) =
        let top = PriorityQueue<int, int>()
        let mutable sum = 0L
        let mutable best = 0L
        let values = nums1.Clone() :?> int[]
        let weights = nums2.Clone() :?> int[]
        Array.Sort<int, int>(weights, values)
        let mutable i = values.Length - 1
        while i >= 0 do
            top.Enqueue(values[i], values[i])
            sum <- sum + int64 values[i]
            if top.Count > k then sum <- Solution.Trim(sum, top.Dequeue())
            if top.Count = k then best <- Solution.Record(best, sum, weights[i])
            i <- i - 1
        best
