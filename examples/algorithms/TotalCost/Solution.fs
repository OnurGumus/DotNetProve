namespace LeetCode.TotalCost

open System
open System.Collections.Generic

/// LeetCode 2462. Split eligible workers into two disjoint queues and replenish only the winning side.
type Solution() =
    /// An empty unseen interval cannot supply another candidate.
    static member internal Refill(lo: int, hi: int, front: bool) =
        if lo > hi then -1 elif front then lo else hi

    /// Original indices preserve their relative order when another worker leaves.
    static member internal PickLeft(left: int, right: int) = left <= right

    /// Add each worker once, even when the two candidate ranges meet.
    member _.TotalCost(costs: int[], k: int, candidates: int) =
        let left = PriorityQueue<int, struct (int * int)>()
        let right = PriorityQueue<int, struct (int * int)>()
        let mutable lo = 0
        let mutable hi = costs.Length - 1
        let fill front =
            let i = Solution.Refill(lo, hi, front)
            if i >= 0 then
                if front then lo <- lo + 1 else hi <- hi - 1
                (if front then left else right).Enqueue(i, struct (costs[i], i))
        for _ in 1 .. candidates do fill true
        for _ in 1 .. candidates do fill false
        let mutable total = 0L
        for _ in 1 .. k do
            let front =
                right.Count = 0 || (left.Count > 0 && Solution.PickLeft(costs[left.Peek()], costs[right.Peek()]))
            let i = (if front then left else right).Dequeue()
            total <- total + int64 costs[i]
            fill front
        total
