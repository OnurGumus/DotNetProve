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

/// The new tail preserves FIFO distance order and attains the shortest possible unseen path.
[<Prove; NoThrow; NoOverflow>]
let ShortestLayer (layer: int) (tail: int) (predecessor: int) =
    Prove.Assume(0 <= layer && layer < 10000)
    Prove.Assume(layer <= tail && tail - layer <= 1)
    Prove.Assume(layer <= predecessor && predecessor < 10000)
    let time = Solution.Arrival(layer)
    tail <= time && time - layer = 1 && time <= predecessor + 1 &&
        (predecessor <> layer || time = predecessor + 1)

/// Reject walls, off-grid moves and repeat discoveries without changing any other mark.
[<Prove; NoThrow; NoOverflow>]
let OpenOnce (row: char[]) (seen: bool[]) (column: int) (index: int) =
    Prove.Assume(0 <= index && index < row.Length && row.Length <= 100)
    Prove.Assume(seen.Length = row.Length)
    let old = seen[index]
    let openCell = column >= 0 && column < row.Length && row[column] = '.' && not seen[column]
    let added = Solution.Mark(row, seen, column)
    added = openCell && (index <> column || not added || seen[index]) &&
        (index = column && added || seen[index] = old) && not (Solution.Mark(row, seen, column))
