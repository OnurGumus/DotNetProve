module LeetCode.EditDistance.Proof

open System.Diagnostics.Contracts

let inline private valid (value: int) diagonal left above same =
    if same then value = diagonal
    else value <= left + 1 && value <= above + 1 && value <= diagonal + 1 &&
         (value = left + 1 || value = above + 1 || value = diagonal + 1)

/// Equal characters need no edit. Otherwise pay once for insertion, deletion or replacement.
[<Prove; NoThrow; NoOverflow>]
let CheapestEdit (diagonal: int) (left: int) (above: int) (same: bool) =
    Prove.Assume(0 <= diagonal && diagonal <= 500)
    Prove.Assume(0 <= left && left <= 500)
    Prove.Assume(0 <= above && above <= 500)
    let value = Solution.Cell(diagonal, left, above, same)
    valid value diagonal left above same

/// A row starts at a multiple of 1024. The low ten bits give the prefix length of b.
[<Prove; NoThrow; NoOverflow>]
let EditDistanceTable (a: string) (b: string) (table: int[]) =
    Prove.Assume(a.Length <= 500 && b.Length <= 500)
    Prove.Assume(table.Length = 1024 * a.Length + b.Length + 1)
    Prove.Assume(Contract.ForAll(0, b.Length + 1, fun j -> table[j] = j))
    Prove.Assume(Contract.ForAll(0, table.Length, fun k -> (k &&& 1023) <> 0 || table[k] = (k >>> 10)))
    Prove.Assume(Contract.ForAll(0, table.Length, fun k ->
        (k &&& 1023) > b.Length || 0 <= table[k] && table[k] <= 500))
    Prove.Assume(Contract.ForAll(0, table.Length, fun k ->
        k < 1024 || (k &&& 1023) = 0 || (k &&& 1023) > b.Length ||
        valid table[k] table[k - 1025] table[k - 1] table[k - 1024]
            (a[(k >>> 10) - 1] = b[(k &&& 1023) - 1])))
    Solution().MinDistance(a, b) = table[table.Length - 1]
