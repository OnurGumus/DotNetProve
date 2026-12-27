module LeetCode.LongestSubsequence.Proof

open System.Diagnostics.Contracts

/// Match equal last characters. Otherwise discard one endpoint and keep the longer subsequence.
[<Prove; NoThrow; NoOverflow>]
let BestSubsequence (diagonal: int) (left: int) (above: int) (same: bool) =
    Prove.Assume(0 <= diagonal && diagonal <= 1000)
    Prove.Assume(0 <= left && left <= 1000)
    Prove.Assume(0 <= above && above <= 1000)
    let value = Solution.Cell(diagonal, left, above, same)
    if same then value = diagonal + 1
    else value >= left && value >= above && (value = left || value = above)

/// A row starts at a multiple of 1024. The low ten bits give the prefix length of b.
[<Prove; NoThrow; NoOverflow>]
let LongestSubsequenceTable (a: string) (b: string) (table: int[]) =
    Prove.Assume(a.Length <= 1000 && b.Length <= 1000)
    Prove.Assume(table.Length = 1024 * a.Length + b.Length + 1)
    Prove.Assume(Contract.ForAll(0, b.Length + 1, fun j -> table[j] = 0))
    Prove.Assume(Contract.ForAll(0, table.Length, fun k -> (k &&& 1023) <> 0 || table[k] = 0))
    Prove.Assume(Contract.ForAll(0, table.Length, fun k ->
        (k &&& 1023) > b.Length || 0 <= table[k] && table[k] <= 1000))
    Prove.Assume(Contract.ForAll(0, table.Length, fun k ->
        k < 1024 || (k &&& 1023) = 0 || (k &&& 1023) > b.Length ||
        int64 table[k] =
            (if a[(k >>> 10) - 1] = b[(k &&& 1023) - 1] then 1L + int64 table[k - 1025]
                else int64 (max table[k - 1] table[k - 1024]))))
    Solution().LongestCommonSubsequence(a, b) = table[table.Length - 1]

[<LoopProof("LongestCommonSubsequence#1")>]
let LongestCommonSubsequenceLoop1 (row: int[]) (a: string) (i: int) (table: int[]) =
    Prove.Invariant(1 <= i && i <= a.Length + 1)
    Prove.Invariant(Contract.ForAll(1024 * (i - 1), 1024 * (i - 1) + row.Length,
        fun k -> row[k &&& 1023] = table[k]))
    Prove.Modifies(row, 0, row.Length)
    int64 (a.Length + 1 - i)

[<LoopProof("LongestCommonSubsequence#2")>]
let LongestCommonSubsequenceLoop2 (row: int[]) (i: int) (j: int) (diagonal: int) (table: int[]) =
    Prove.Invariant(1 <= j && j <= row.Length)
    Prove.Invariant((diagonal = table[1024 * (i - 1) + j - 1]))
    Prove.Invariant(Contract.ForAll(1024 * i, 1024 * i + j, fun k -> row[k &&& 1023] = table[k]))
    Prove.Invariant(Contract.ForAll(1024 * i + j, 1024 * i + row.Length, fun k -> row[k &&& 1023] = table[k - 1024]))
    Prove.Invariant(row[j - 1] = table[1024 * i + j - 1])
    Prove.Invariant(j = row.Length || row[j] = table[1024 * (i - 1) + j])
    Prove.Modifies(row, 1, row.Length)
    int64 (row.Length - j)
