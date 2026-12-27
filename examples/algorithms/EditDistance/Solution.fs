namespace LeetCode.EditDistance

open System
#if PROOF
open System.Diagnostics.Contracts
#endif

/// LeetCode 72. Save the diagonal before overwriting a row.
type Solution() =
    /// Equal characters need no edit. Otherwise pay once for insertion, deletion or replacement.
    static member internal Cell(diagonal: int, left: int, above: int, same: bool) =
        if same then diagonal else 1 + min diagonal (min left above)

    /// Save each old entry for the next column before writing its replacement.
#if PROOF
    member _.MinDistance(a: string, b: string, table: int[]) =
#else
    member _.MinDistance(a: string, b: string) =
#endif
        let row = Array.zeroCreate<int> (b.Length + 1)
        let mutable col = 0
        while col < row.Length do
#if PROOF
            Prove.Invariant(0 <= col && col <= row.Length)
            Prove.Invariant(Contract.ForAll(0, col, fun k -> row[k] = k))
            Prove.Modifies(row, 0, row.Length)
            Prove.Decreases(int64 (row.Length - col))
#endif
            row[col] <- col
            col <- col + 1
        let mutable i = 1
        while i <= a.Length do
#if PROOF
            Prove.Invariant(1 <= i && i <= a.Length + 1)
            Prove.Invariant(Contract.ForAll(1024 * (i - 1), 1024 * (i - 1) + row.Length,
                fun k -> row[k &&& 1023] = table[k]))
            Prove.Modifies(row, 0, row.Length)
            Prove.Decreases(int64 (a.Length + 1 - i))
#endif
            let mutable diagonal = row[0]
            row[0] <- i
            let mutable j = 1
            while j <= b.Length do
#if PROOF
                Prove.Invariant(1 <= j && j <= row.Length)
                Prove.Invariant((diagonal = table[1024 * (i - 1) + j - 1]))
                Prove.Invariant(Contract.ForAll(1024 * i, 1024 * i + j, fun k -> row[k &&& 1023] = table[k]))
                Prove.Invariant(Contract.ForAll(1024 * i + j, 1024 * i + row.Length, fun k -> row[k &&& 1023] = table[k - 1024]))
                Prove.Modifies(row, 1, row.Length)
                Prove.Decreases(int64 (row.Length - j))
                Contract.Assert((row[j - 1] = table[1024 * i + j - 1]))
                Contract.Assert((row[j] = table[1024 * (i - 1) + j]))
#endif
                let above = row[j]
                row[j] <- Solution.Cell(diagonal, row[j - 1], above, a[i - 1] = b[j - 1])
#if PROOF
                Contract.Assert((row[j] = table[1024 * i + j]))
#endif
                diagonal <- above
                j <- j + 1
            i <- i + 1
        row[b.Length]
