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

[<LoopProof("UniquePaths#3")>]
let UniquePathsLoop3 (paths: int[]) (j: int) (rows: int[]) (i: int) =
    Prove.Invariant(1 <= j && j <= paths.Length)
    Prove.Invariant(Contract.ForAll(128 * i, 128 * i + j, fun k -> paths[k &&& 127] = rows[k]))
    Prove.Invariant(Contract.ForAll(128 * i + j, 128 * i + paths.Length, fun k ->
        paths[k &&& 127] = rows[k - 128] &&
        int64 rows[k] = int64 rows[k - 1] + int64 paths[k &&& 127]))
    Prove.Invariant(paths[j - 1] = rows[128 * i + j - 1])
    Prove.Invariant(j = paths.Length || int64 paths[j] + int64 paths[j - 1] = int64 rows[128 * i + j])
    Prove.Modifies(paths, 1, paths.Length)
    int64 (paths.Length - j)

[<LoopProof("UniquePaths#1")>]
let UniquePathsLoop1 (paths: int[]) (n: int) (k: int) =
    Prove.Invariant(0 <= k && k <= n)
    Prove.Invariant(Contract.ForAll(0, k, fun j -> paths[j] = 1))
    Prove.Modifies(paths, 0, n)
    int64 (n - k)

[<LoopProof("UniquePaths#2")>]
let UniquePathsLoop2 (paths: int[]) (n: int) (m: int) (i: int) (rows: int[]) =
    Prove.Invariant(1 <= i && i <= m)
    Prove.Invariant(Contract.ForAll(128 * (i - 1), 128 * (i - 1) + n, fun k ->
        paths[k &&& 127] = rows[k]))
    Prove.Modifies(paths, 1, n)
    int64 (m - i)
