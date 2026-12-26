namespace LeetCode.NearestExit

open System
open System.Collections.Generic

/// LeetCode 1926. Breadth-first search reaches each open cell at its shortest distance.
type Solution() =
    /// A boundary entrance cannot count as its own exit.
    static member internal Exit(r: int, c: int, rows: int, cols: int, distance: int) =
        distance > 0 && (r = 0 || r = rows - 1 || c = 0 || c = cols - 1)

    /// FIFO order makes the first accepted distance minimal.
    member _.NearestExit(maze: char[][], entrance: int[]) =
        let rows, cols = maze.Length, maze[0].Length
        let work = Queue<int * int * int>()
        let seen = Array2D.zeroCreate<bool> rows cols
        let visit r c d =
            if r >= 0 && r < rows && c >= 0 && c < cols && maze[r][c] = '.' && not seen[r,c] then
                seen[r,c] <- true
                work.Enqueue((r, c, d))
        visit entrance[0] entrance[1] 0
        let mutable answer = -1
        while work.Count > 0 && answer = -1 do
            let r, c, d = work.Dequeue()
            if Solution.Exit(r, c, rows, cols, d) then answer <- d
            else
                visit (r - 1) c (d + 1)
                visit (r + 1) c (d + 1)
                visit r (c - 1) (d + 1)
                visit r (c + 1) (d + 1)
        answer
