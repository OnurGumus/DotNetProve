module LeetCode.EqualPairs.Proof

open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

/// Equality requires agreement at every coordinate of a row and a column.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let private equal (grid: int[][]) row col =
    Contract.ForAll(0, grid.Length, fun k -> grid[row][k] = grid[k][col])

[<MethodImpl(MethodImplOptions.NoInlining)>]
let private expected (grid: int[][]) =
    let mutable count = 0
    let mutable row = 0
    while row < grid.Length do
        let mutable col = 0
        while col < grid.Length do
            if equal grid row col then count <- count + 1
            col <- col + 1
        row <- row + 1
    count

/// The input can be any square of side one through 200, including repeated rows.
[<Prove; NoThrow; NoOverflow>]
let CountsExactlyEqualPairs (grid: int[][]) =
    Prove.Assume(1 <= grid.Length && grid.Length <= 200)
    Prove.Assume(Contract.ForAll(0, grid.Length, fun r -> not (obj.ReferenceEquals(grid[r], null)) && grid[r].Length = grid.Length))
    let count = expected grid
    Solution().EqualPairs(grid) = count
