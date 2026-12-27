namespace LeetCode.ReorderRoutes

open System.Collections.Generic

/// LeetCode 1466. Charge an edge once if it points from parent to child.
type Solution() =
    member _.MinReorder(n: int, connections: int[][]) =
        let graph = Array.zeroCreate<ResizeArray<struct (int * int)>> n
        let mutable i = 0
        while i < n do
            graph[i] <- ResizeArray()
            i <- i + 1
        let mutable e = 0
        while e < connections.Length do
            let edge = connections[e]
            graph[edge[0]].Add(struct (edge[1], 1))
            graph[edge[1]].Add(struct (edge[0], 0))
            e <- e + 1

        let work = Stack<struct (int * int)>()
        work.Push(struct (0, -1))
        let mutable total = 0
        while work.Count > 0 do
            let struct (city, parent) = work.Pop()
            let roads = graph[city]
            let mutable j = 0
            while j < roads.Count do
                let struct (next, cost) = roads[j]
                if next <> parent then
                    total <- total + cost
                    work.Push(struct (next, city))
                j <- j + 1
        total
