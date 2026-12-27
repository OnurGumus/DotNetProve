namespace LeetCode.RottingOranges

open System
open System.Collections.Generic

/// LeetCode 994. Start all rotten cells at minute zero so their waves spread together.
type Solution() =
    member _.OrangesRotting(grid: int[][]) =
        let rows = grid.Length
        let cols = grid[0].Length
        let work = Queue<struct (int * int * int)>()
        let moves = [| struct (-1, 0); struct (1, 0); struct (0, -1); struct (0, 1) |]
        let mutable fresh = 0
        let mutable minutes = 0
        let mutable i = 0
        while i < rows do
            let mutable j = 0
            while j < cols do
                if grid[i][j] = 1 then fresh <- fresh + 1
                if grid[i][j] = 2 then work.Enqueue(struct (i, j, 0))
                j <- j + 1
            i <- i + 1

        while work.Count > 0 do
            let struct (r, c, d) = work.Dequeue()
            minutes <- d
            let mutable k = 0
            while k < moves.Length do
                let struct (dr, dc) = moves[k]
                let y = r + dr
                let x = c + dc
                if y >= 0 && y < rows && x >= 0 && x < cols && grid[y][x] = 1 then
                    grid[y][x] <- 2
                    fresh <- fresh - 1
                    work.Enqueue(struct (y, x, d + 1))
                k <- k + 1
        if fresh = 0 then minutes else -1
