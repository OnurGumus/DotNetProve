namespace LeetCode.EditDistance

open System

/// LeetCode 72. Save the diagonal before overwriting a row.
type Solution() =
    /// Equal characters need no edit. Otherwise pay once for insertion, deletion or replacement.
    static member internal Cell(diagonal: int, left: int, above: int, same: bool) =
        if same then diagonal else 1 + min diagonal (min left above)

    /// Save each old entry for the next column before writing its replacement.
    member _.MinDistance(a: string, b: string) =
        let row = Array.init (b.Length + 1) id
        for i = 1 to a.Length do
            let mutable diagonal = row[0]
            row[0] <- i
            for j = 1 to b.Length do
                let above = row[j]
                row[j] <- Solution.Cell(diagonal, row[j - 1], above, a[i - 1] = b[j - 1])
                diagonal <- above
        row[b.Length]
