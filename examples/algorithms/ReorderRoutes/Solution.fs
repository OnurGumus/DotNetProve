namespace LeetCode.ReorderRoutes

open System
open System.Collections.Generic

/// LeetCode 1466. Root the underlying undirected tree at zero and charge outward edges.
type Solution() =
    /// The edge back to the parent was already accounted for.
    static member internal Charge(total: int, city: int, parent: int, next: int, source: int) =
        total + (if next = parent then 0 else Solution.Cost(city, source))

    /// A reversal is needed precisely when the original source is the parent.
    static member internal Cost(parent: int, source: int) = if parent = source then 1 else 0

    /// Keep the original source even on the reverse entry of an adjacency list.
    member _.MinReorder(n: int, connections: int[][]) =
        let graph = Array.init n (fun _ -> ResizeArray<int * int>())
        for road in connections do
            graph[road[0]].Add((road[1], road[0]))
            graph[road[1]].Add((road[0], road[0]))
        let work = Stack<int * int>()
        work.Push((0, -1))
        let mutable total = 0
        while work.Count > 0 do
            let city, parent = work.Pop()
            for next, source in graph[city] do
                total <- Solution.Charge(total, city, parent, next, source)
                if next <> parent then work.Push((next, city))
        total
