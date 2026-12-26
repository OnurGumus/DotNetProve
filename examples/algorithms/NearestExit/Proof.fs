module LeetCode.NearestExit.Proof

open System

/// A noninitial cell qualifies exactly when a cardinal neighbor lies outside the grid.
[<Prove; NoThrow; NoOverflow>]
let BoundaryAfterMove (r: int) (c: int) (rows: int) (cols: int) (d: int) =
    Prove.Assume(0 <= r && r < rows && rows <= 100)
    Prove.Assume(0 <= c && c < cols && cols <= 100)
    Prove.Assume(0 <= d && d <= 9999)
    Solution.Exit(r, c, rows, cols, d) = (d <> 0 &&
        (r - 1 < 0 || r + 1 >= rows || c - 1 < 0 || c + 1 >= cols))
