module LeetCode.UniquePaths.Proof

open System.Diagnostics.Contracts

[<Prove; NoThrow; NoOverflow>]
let GridPaths (m: int) (n: int) (rows: int[]) =
    Prove.Assume(1 <= m && m <= 100 && 1 <= n && n <= 100 && rows.Length = 128 * (m - 1) + n)
    Prove.Assume(Contract.ForAll(0, n, fun j -> rows[j] = 1))
    Prove.Assume(Contract.ForAll(0, rows.Length, fun k -> (k &&& 127) <> 0 || rows[k] = 1))
    Prove.Assume(Contract.ForAll(0, rows.Length, fun k ->
        k < 128 || (k &&& 127) = 0 || (k &&& 127) >= n || int64 rows[k] = int64 rows[k - 128] + int64 rows[k - 1]))
    Solution().UniquePaths(m, n) = rows[128 * (m - 1) + n - 1]
