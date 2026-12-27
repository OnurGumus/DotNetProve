namespace LeetCode.NearestExit

open System
open System.Collections.Generic

/// LeetCode 1926. Breadth-first search reaches each open cell at its shortest distance.
type Solution() =
    /// A first discovery crosses one edge from the current FIFO layer.
    static member internal Arrival(layer: int) =
        layer + 1

    /// A boundary entrance cannot count as its own exit.
    static member internal Exit(r: int, c: int, rows: int, cols: int, distance: int) =
        distance > 0 && (r = 0 || r = rows - 1 || c = 0 || c = cols - 1)

    /// Only the first approach to an open cell can schedule it.
    static member internal Mark(row: char[], seen: bool[], column: int) =
        if column < 0 || column >= row.Length || row[column] <> '.' || seen[column] then false
        else
            seen[column] <- true
            true

    /// FIFO order makes the first accepted distance minimal.
    member _.NearestExit(maze: char[][], entrance: int[]) =
        let rows, cols = maze.Length, maze[0].Length
        let work = Queue<int * int * int>()
        let seen = Array.init rows (fun _ -> Array.zeroCreate<bool> cols)
        let visit r c d =
            if r >= 0 && r < rows && Solution.Mark(maze[r], seen[r], c) then
                work.Enqueue((r, c, d))
        visit entrance[0] entrance[1] 0
        let mutable answer = -1
        while work.Count > 0 && answer = -1 do
            let r, c, d = work.Dequeue()
            if Solution.Exit(r, c, rows, cols, d) then answer <- d
            else
                let next = Solution.Arrival d
                visit (r - 1) c next
                visit (r + 1) c next
                visit r (c - 1) next
                visit r (c + 1) next
        answer
