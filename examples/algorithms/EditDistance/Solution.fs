namespace LeetCode.EditDistance

open System

/// LeetCode 72. Save the diagonal before overwriting a row.
type Solution() =
    /// Equal characters need no edit. Otherwise pay once for insertion, deletion or replacement.
    static member internal Cell(diagonal: int, left: int, above: int, same: bool) =
        if same then diagonal else 1 + min diagonal (min left above)

    /// Save each old entry for the next column before writing its replacement.
    member _.MinDistance(a: string, b: string) =
        let row = Array.zeroCreate<int> (b.Length + 1)
        let mutable col = 0
        while col < row.Length do
            row[col] <- col
            col <- col + 1
        let mutable i = 1
        while i <= a.Length do
            let mutable diagonal = row[0]
            row[0] <- i
            let mutable j = 1
            while j <= b.Length do
                let above = row[j]
                row[j] <- Solution.Cell(diagonal, row[j - 1], above, a[i - 1] = b[j - 1])
                diagonal <- above
                j <- j + 1
            i <- i + 1
        row[b.Length]
