namespace LeetCode.UniquePaths

#if PROOF
open System.Diagnostics.Contracts
#endif

/// LeetCode 62. Split paths by their last move.
type Solution() =
    /// Columns before j have advanced. The others still represent the preceding row.
#if PROOF
    static member internal Advance(row: int[], expected: int[], offset: int) =
#else
    static member internal Advance(row: int[]) =
#endif
        let mutable j = 1
        while j < row.Length do
#if PROOF
            Prove.Invariant(1 <= j && j <= row.Length)
            Prove.Invariant(Contract.ForAll(offset, offset + j, fun k -> row[k &&& 127] = expected[k]))
            Prove.Invariant(Contract.ForAll(offset + j, offset + row.Length, fun k ->
                (offset = 0 || row[k &&& 127] = expected[k - 128]) &&
                int64 expected[k] = int64 expected[k - 1] + int64 row[k &&& 127]))
            Prove.Modifies(row, 1, row.Length)
            Prove.Decreases(int64 (row.Length - j))
            Contract.Assert((row[j - 1] = expected[offset + j - 1]))
            Contract.Assert((int64 row[j] + int64 row[j - 1] = int64 expected[offset + j]))
#endif
            row[j] <- row[j] + row[j - 1]
            j <- j + 1

    /// The first row has only one route per cell. Each sweep adds a down move.
#if PROOF
    member _.UniquePaths(m: int, n: int, rows: int[]) =
#else
    member _.UniquePaths(m: int, n: int) =
#endif
        let paths = Array.zeroCreate<int> n
        let mutable k = 0
        while k < n do
#if PROOF
            Prove.Invariant(0 <= k && k <= n)
            Prove.Invariant(Contract.ForAll(0, k, fun j -> paths[j] = 1))
            Prove.Modifies(paths, 0, n)
            Prove.Decreases(int64 (n - k))
#endif
            paths[k] <- 1
            k <- k + 1
        let mutable i = 1
        while i < m do
#if PROOF
            Prove.Invariant(1 <= i && i <= m)
            Prove.Invariant(Contract.ForAll(128 * (i - 1), 128 * (i - 1) + n, fun k ->
                paths[k &&& 127] = rows[k]))
            Prove.Modifies(paths, 1, n)
            Prove.Decreases(int64 (m - i))
            Solution.Advance(paths, rows, 128 * i)
#else
            Solution.Advance(paths)
#endif
            i <- i + 1
        paths[n - 1]
