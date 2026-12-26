namespace LeetCode.Provinces

open System
open System.Collections.Generic

/// LeetCode 547. Start one traversal for each city still outside all earlier components.
type Solution() =
    /// A self-loop and an edge back into the component both lead to marked cities.
    static member internal Expand(edge: int, visited: bool) = edge = 1 && not visited

    /// The first unmarked city in a component is its sole contribution to the count.
    member _.FindCircleNum(isConnected: int[][]) =
        let n = isConnected.Length
        let seen = Array.zeroCreate<bool> n
        let work = Stack<int>()
        let mutable groups = 0
        for start in 0 .. n - 1 do
            if not seen[start] then
                groups <- groups + 1
                seen[start] <- true
                work.Push start
                while work.Count > 0 do
                    let city = work.Pop()
                    for j in 0 .. n - 1 do
                        if Solution.Expand(isConnected[city][j], seen[j]) then
                            seen[j] <- true
                            work.Push j
        groups
