module LeetCode.EditDistance.Proof

open System.Diagnostics.Contracts

/// Equal characters need no edit. Otherwise pay once for insertion, deletion or replacement.
[<Prove; NoThrow; NoOverflow>]
let CheapestEdit (diagonal: int) (left: int) (above: int) (same: bool) =
    Prove.Assume(0 <= diagonal && diagonal <= 500)
    Prove.Assume(0 <= left && left <= 500)
    Prove.Assume(0 <= above && above <= 500)
    let value = Solution.Cell(diagonal, left, above, same)
    if same then value = diagonal
    else value <= left + 1 && value <= above + 1 && value <= diagonal + 1 && (value = left + 1 || value = above + 1 || value = diagonal + 1)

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
        int64 table[k] =
            (if a[(k >>> 10) - 1] = b[(k &&& 1023) - 1] then int64 table[k - 1025]
                else 1L + int64 (min table[k - 1025] (min table[k - 1] table[k - 1024])))))
    Solution().MinDistance(a, b) = table[table.Length - 1]

[<LoopProof("MinDistance#1")>]
let MinDistanceLoop1 (row: int[]) (col: int) =
    Prove.Invariant(0 <= col && col <= row.Length)
    Prove.Invariant(Contract.ForAll(0, col, fun k -> row[k] = k))
    Prove.Modifies(row, 0, row.Length)
    int64 (row.Length - col)

[<LoopProof("MinDistance#2")>]
let MinDistanceLoop2 (row: int[]) (a: string) (i: int) (table: int[]) =
    Prove.Invariant(1 <= i && i <= a.Length + 1)
    Prove.Invariant(Contract.ForAll(1024 * (i - 1), 1024 * (i - 1) + row.Length,
        fun k -> row[k &&& 1023] = table[k]))
    Prove.Modifies(row, 0, row.Length)
    int64 (a.Length + 1 - i)

[<LoopProof("MinDistance#3")>]
let MinDistanceLoop3 (row: int[]) (i: int) (j: int) (diagonal: int) (table: int[]) =
    Prove.Invariant(1 <= j && j <= row.Length)
    Prove.Invariant((diagonal = table[1024 * (i - 1) + j - 1]))
    Prove.Invariant(Contract.ForAll(1024 * i, 1024 * i + j, fun k -> row[k &&& 1023] = table[k]))
    Prove.Invariant(Contract.ForAll(1024 * i + j, 1024 * i + row.Length, fun k -> row[k &&& 1023] = table[k - 1024]))
    Prove.Invariant(row[j - 1] = table[1024 * i + j - 1])
    Prove.Invariant(j = row.Length || row[j] = table[1024 * (i - 1) + j])
    Prove.Modifies(row, 1, row.Length)
    int64 (row.Length - j)
