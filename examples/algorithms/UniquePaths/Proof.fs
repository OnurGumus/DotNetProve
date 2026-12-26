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
    Solution.Advance(row, expected)
    Contract.ForAll(0, row.Length, fun i -> row[i] = expected[i])
