namespace LeetCode.UniquePaths

#if PROOF
open System.Diagnostics.Contracts
#endif

/// LeetCode 62. Split paths by their last move.
type Solution() =
    /// Columns before j have advanced. The others still represent the preceding row.
#if PROOF
    static member internal Advance(row: int[], expected: int[]) =
#else
    static member internal Advance(row: int[]) =
#endif
        let mutable j = 1
        while j < row.Length do
#if PROOF
            Prove.Invariant(1 <= j && j <= row.Length)
            Prove.Invariant(Contract.ForAll(0, j, fun k -> row[k] = expected[k]))
            Prove.Invariant(Contract.ForAll(j, row.Length, fun k ->
                int64 expected[k] = int64 expected[k - 1] + int64 row[k]))
            Prove.Modifies(row, 1, row.Length)
            Prove.Decreases(int64 (row.Length - j))
#endif
            row[j] <- row[j] + row[j - 1]
            j <- j + 1

    /// The first row has only one route per cell. Each sweep adds a down move.
#if PROOF
    // Each sweep can be checked against its own reference row.
    member _.UniquePaths(m: int, n: int, rows: int[][]) =
#else
    member _.UniquePaths(m: int, n: int) =
#endif
        let paths = Array.create n 1
        for i = 1 to m - 1 do
#if PROOF
            Solution.Advance(paths, rows[i])
#else
            Solution.Advance(paths)
#endif
        paths[n - 1]
