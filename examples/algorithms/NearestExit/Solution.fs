namespace LeetCode.NearestExit

open System
open System.Collections.Generic

/// LeetCode 1926. Breadth-first search reaches each open cell at its shortest distance.
type Solution() =
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    static member private Exit(row: int, col: int, rows: int, cols: int, distance: int) =
        distance > 0 && (row = 0 || row = rows - 1 || col = 0 || col = cols - 1)

    member _.NearestExit(maze: char[][], entrance: int[]) =
        let rows = maze.Length
        let cols = maze[0].Length
        let seen = Array.zeroCreate<bool> (rows * cols)
        let work = Queue<struct (int * int * int)>()
        let moves = [| struct (-1, 0); struct (1, 0); struct (0, -1); struct (0, 1) |]
        let mutable answer = -1
        let startRow = entrance[0]
        let startCol = entrance[1]
        seen[startRow * cols + startCol] <- true
        work.Enqueue(struct (startRow, startCol, 0))

        while work.Count > 0 do
            let struct (r, c, d) = work.Dequeue()
            if answer < 0 && Solution.Exit(r, c, rows, cols, d) then answer <- d
            let mutable k = 0
            while k < moves.Length do
                let struct (dr, dc) = moves[k]
                let y = r + dr
                let x = c + dc
                if y >= 0 && y < rows && x >= 0 && x < cols &&
                   maze[y][x] = '.' && not seen[y * cols + x] then
                    seen[y * cols + x] <- true
                    work.Enqueue(struct (y, x, d + 1))
                k <- k + 1
        answer
