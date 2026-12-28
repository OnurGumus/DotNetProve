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

    /// Queue a half-open range by cost and then by original position.
    static member internal Candidates(costs: int[], start: int, finish: int) =
        let window = PriorityQueue<int, struct (int * int)>()
        let mutable i = start
        while i < finish do
            window.Enqueue(i, struct (costs[i], i))
            i <- i + 1
        window

    /// Remove the cheapest eligible worker and replenish the winning side.
    static member internal Hire(costs: int[], left: PriorityQueue<int, struct (int * int)>,
                                right: PriorityQueue<int, struct (int * int)>, lo: int, hi: int) =
        let front =
            right.Count = 0 || (left.Count > 0 && Solution.PickLeft(costs[left.Peek()], costs[right.Peek()]))
        let window = if front then left else right
        let worker = window.Dequeue()
        let next = Solution.Refill(lo, hi, front)
        if next >= 0 then window.Enqueue(next, struct (costs[next], next))
        worker

    /// Only the interval between the two windows is still unseen.
    member _.TotalCost(costs: int[], k: int, candidates: int) =
        let mutable lo = candidates
        let mutable hi = Math.Max(lo, costs.Length - candidates) - 1
        let left = Solution.Candidates(costs, 0, lo)
        let right = Solution.Candidates(costs, hi + 1, costs.Length)
        let mutable total = 0L
        let mutable round = 0
        while round < k do
            let worker = Solution.Hire(costs, left, right, lo, hi)
            total <- total + int64 costs[worker]
            if lo <= hi then
                if worker < lo then lo <- lo + 1 else hi <- hi - 1
            round <- round + 1
        total
