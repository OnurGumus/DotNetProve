namespace LeetCode.RottingOranges

open System
open System.Collections.Generic

/// LeetCode 994. Start all rotten cells at minute zero so their waves spread together.
type Solution() =
    /// Mark each infection when enqueuing the cell so it can be counted just once.
    static member internal Infect(row: int[], column: int) =
        if row[column] <> 1 then false
        else
            row[column] <- 2
            true

    /// The final timestamp is zero if there were no fresh cells to begin with.
    member _.OrangesRotting(grid: int[][]) =
        let rows, cols = grid.Length, grid[0].Length
        let mutable fresh = 0
        let mutable minutes = 0
        let queue = Queue<int * int * int>()
        for r in 0 .. rows - 1 do
            for c in 0 .. cols - 1 do
                if grid[r][c] = 1 then fresh <- fresh + 1
                elif grid[r][c] = 2 then queue.Enqueue((r, c, 0))
        let spread r c time =
            if r >= 0 && r < rows && c >= 0 && c < cols && Solution.Infect(grid[r], c) then
                fresh <- fresh - 1
                minutes <- time
                queue.Enqueue((r, c, time))
        while queue.Count > 0 do
            let r, c, t = queue.Dequeue()
            spread (r - 1) c (t + 1)
            spread (r + 1) c (t + 1)
            spread r (c - 1) (t + 1)
            spread r (c + 1) (t + 1)
        if fresh = 0 then minutes else -1
