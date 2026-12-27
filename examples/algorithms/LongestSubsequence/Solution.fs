namespace LeetCode.LongestSubsequence

open System
#if PROOF
open System.Diagnostics.Contracts
#endif

/// LeetCode 1143. Save the diagonal before overwriting a row.
type Solution() =
    /// Match equal last characters. Otherwise discard one endpoint and keep the longer subsequence.
    static member internal Cell(diagonal: int, left: int, above: int, same: bool) =
        if same then diagonal + 1 else max left above

    /// Save each old entry for the next column before writing its replacement.
#if PROOF
    member _.LongestCommonSubsequence(a: string, b: string, table: int[]) =
#else
    member _.LongestCommonSubsequence(a: string, b: string) =
#endif
        let row = Array.zeroCreate<int> (b.Length + 1)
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
            // The empty prefix has no shared letters.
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
