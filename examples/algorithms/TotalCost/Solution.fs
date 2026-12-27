namespace LeetCode.TotalCost

open System
open System.Collections.Generic

/// LeetCode 2462. Split eligible workers into two disjoint queues and replenish only the winning side.
type Solution() =
    /// An empty unseen interval cannot supply another candidate.
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    static member internal HasWorker(lo: int, hi: int) = lo <= hi

    /// Original indices preserve their relative order when another worker leaves.
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    static member internal PickLeft(left: int, right: int) = left <= right

    /// Add each worker once, even when the two candidate ranges meet.
    member _.TotalCost(costs: int[], k: int, candidates: int) =
        let left = PriorityQueue<int, struct (int * int)>()
        let right = PriorityQueue<int, struct (int * int)>()
        let mutable lo = 0
        let mutable hi = costs.Length - 1
        let mutable total = 0L
        let mutable round = 0
        while round < k do
            while left.Count < candidates && Solution.HasWorker(lo, hi) do
                left.Enqueue(lo, struct (costs[lo], lo))
                lo <- lo + 1
            while right.Count < candidates && Solution.HasWorker(lo, hi) do
                right.Enqueue(hi, struct (costs[hi], hi))
                hi <- hi - 1
            let front =
                right.Count = 0 || (left.Count > 0 && Solution.PickLeft(costs[left.Peek()], costs[right.Peek()]))
            let i = (if front then left else right).Dequeue()
            total <- total + int64 costs[i]
            round <- round + 1
        total
