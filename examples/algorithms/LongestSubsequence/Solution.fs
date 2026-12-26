namespace LeetCode.LongestSubsequence

open System

/// LeetCode 1143. Save the diagonal before overwriting a row.
type Solution() =
    /// Match equal last characters. Otherwise discard one endpoint and keep the longer subsequence.
    static member internal Cell(diagonal: int, left: int, above: int, same: bool) =
        if same then diagonal + 1 else max left above

    /// Save each old entry for the next column before writing its replacement.
    member _.LongestCommonSubsequence(a: string, b: string) =
        let row = Array.zeroCreate<int> (b.Length + 1)
        for i = 1 to a.Length do
            let mutable diagonal = row[0]
            // The empty prefix has no shared letters.
            for j = 1 to b.Length do
                let above = row[j]
                row[j] <- Solution.Cell(diagonal, row[j - 1], above, a[i - 1] = b[j - 1])
                diagonal <- above
        row[b.Length]
