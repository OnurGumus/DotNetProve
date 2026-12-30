module LeetCode.LongestSubsequence.Proof

open System.Diagnostics.Contracts

let private valid (value: int) diagonal left above same =
    if same then value = diagonal + 1
    else value >= left && value >= above && (value = left || value = above)

/// Match equal last characters. Otherwise discard one endpoint and keep the longer subsequence.
[<Prove; NoThrow; NoOverflow>]
let BestSubsequence (diagonal: int) (left: int) (above: int) (same: bool) =
    Prove.Assume(0 <= diagonal && diagonal <= 1000)
    Prove.Assume(0 <= left && left <= 1000)
    Prove.Assume(0 <= above && above <= 1000)
    let value = Solution.Cell(diagonal, left, above, same)
    valid value diagonal left above same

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
        valid table[k] table[k - 1025] table[k - 1] table[k - 1024]
            (a[(k >>> 10) - 1] = b[(k &&& 1023) - 1])))
    Solution().LongestCommonSubsequence(a, b) = table[table.Length - 1]
