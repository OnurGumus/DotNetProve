namespace LeetCode.Provinces

open System
open System.Collections.Generic

/// LeetCode 547. Start one traversal for each city still outside all earlier components.
type Solution() =
    /// The first unmarked city in a component is its sole contribution to the count.
    member _.FindCircleNum(isConnected: int[][]) =
        let n = isConnected.Length
        let mutable groups = 0
        let seen = Array.zeroCreate<bool> n
        let work = Stack<int>()
        let mutable start = 0
        while start < n do
            if not seen[start] then
                groups <- groups + 1
                seen[start] <- true
                work.Push start
                while work.Count > 0 do
                    let city = work.Pop()
                    let mutable j = 0
                    while j < n do
                        if isConnected[city][j] = 1 && not seen[j] then
                            seen[j] <- true
                            work.Push j
                        j <- j + 1
            start <- start + 1
        groups
