module LeetCode.UniquePaths.Proof

open System.Diagnostics.Contracts

/// The new row is the sequence of prefix sums of the old row.
[<Prove; NoThrow; NoOverflow>]
let DisjointArrivals (row: int[]) (expected: int[]) =
    Prove.Assume(1 <= row.Length && row.Length <= 100 && expected.Length = row.Length)
    Prove.Assume(not (obj.ReferenceEquals(row, expected)) && row[0] = 1 && expected[0] = 1)
    Prove.Assume(Contract.ForAll(1, row.Length, fun i ->
        int64 expected[i] = int64 expected[i - 1] + int64 row[i]))
    Prove.Modifies(row, 1, row.Length)
    Solution.Advance(row, expected, 0)
    Contract.ForAll(0, row.Length, fun i -> row[i] = expected[i])

/// Reserve 128 positions per row so the low seven bits select a column.
/// Only the first n positions participate in the path recurrence.
[<Prove; NoThrow; NoOverflow>]
let GridPaths (m: int) (n: int) (rows: int[]) =
    Prove.Assume(1 <= m && m <= 100 && 1 <= n && n <= 100 && rows.Length = 128 * (m - 1) + n)
    Prove.Assume(Contract.ForAll(0, n, fun j -> rows[j] = 1))
    Prove.Assume(Contract.ForAll(0, rows.Length, fun k -> (k &&& 127) <> 0 || rows[k] = 1))
    Prove.Assume(Contract.ForAll(0, rows.Length, fun k ->
        k < 128 || (k &&& 127) = 0 || (k &&& 127) >= n || int64 rows[k] = int64 rows[k - 128] + int64 rows[k - 1]))
    Solution().UniquePaths(m, n, rows) = rows[128 * (m - 1) + n - 1]
