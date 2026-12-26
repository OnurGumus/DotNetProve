namespace LeetCode.EqualPairs

/// Rows and columns are identified by position, so duplicates count separately.
type Solution() =
    static member private Matches(grid: int[][], row: int, col: int) =
        let mutable ok = true
        let mutable k = 0
        while ok && k < grid.Length do
            if grid[row][k] <> grid[k][col] then ok <- false
            k <- k + 1
        ok

    /// Compare each row to all columns, stopping a comparison at its first mismatch.
    member _.EqualPairs(grid: int[][]) =
        let n = grid.Length
        let mutable pairs = 0
        let mutable row = 0
        while row < n do
            let mutable col = 0
            while col < n do
                if Solution.Matches(grid, row, col) then pairs <- pairs + 1
                col <- col + 1
            row <- row + 1
        pairs
