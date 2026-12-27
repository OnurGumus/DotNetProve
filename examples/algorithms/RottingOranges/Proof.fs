module LeetCode.RottingOranges.Proof

open System
open System.Linq

/// Exactly one fresh cell changes per successful infection and the second attempt fails.
[<Prove; NoThrow; NoOverflow>]
let InfectOnce (row: int[]) (c: int) (i: int) =
    Prove.Assume(0 <= c && c < row.Length && row.Length <= 10)
    Prove.Assume(0 <= i && i < row.Length)
    let old = row[i]
    let fresh = row[c] = 1
    let changed = Solution.Infect(row, c)
    changed = fresh && row[i] = (if i = c && fresh then 2 else old) && not (Solution.Infect(row, c))

/// The new tail preserves FIFO distance order and attains the shortest possible unseen path.
[<Prove; NoThrow; NoOverflow>]
let EarliestMinute (layer: int) (tail: int) (predecessor: int) =
    Prove.Assume(0 <= layer && layer < 100)
    Prove.Assume(layer <= tail && tail - layer <= 1)
    Prove.Assume(layer <= predecessor && predecessor < 100)
    let time = Solution.Arrival(layer)
    tail <= time && time - layer = 1 && time <= predecessor + 1 &&
        (predecessor <> layer || time = predecessor + 1)

/// Maintain the fresh count and maximum time when infection succeeds or has no effect.
[<Prove; NoThrow; NoOverflow>]
let RemainingFruit (row: int[]) (column: int) (fresh: int) (minutes: int) (time: int) (reached: int) (initial: int) =
    Prove.Assume(0 <= column && column < row.Length && row.Length <= 10)
    Prove.Assume(0 <= reached && reached <= initial && initial <= 100 && fresh = initial - reached)
    Prove.Assume(0 <= minutes && minutes <= time && time <= 100)
    Prove.Assume(row[column] <> 1 || fresh > 0)
    let changed = Solution.Infect(row, column)
    let infected = reached + (if changed then 1 else 0)
    let left = fresh - (if changed then 1 else 0)
    let last = (if changed then time else minutes)
    let answer = Solution.Finish(left, last)
    left >= 0 && left + infected = initial &&
        last >= minutes && (if infected = initial then answer = last else answer = -1)

[<Prove; NoThrow; NoOverflow>]
let MaximumDistance (grid: int[][]) =
    Prove.Assume(Prove.Rectangular(grid, 10, 10))
    Prove.Assume(Prove.DisjointRows(grid))
    let fresh = Prove.Cells(grid, 1)
    let times = Prove.Distances(Prove.Cells(grid, 2), fresh, fresh, Adjacency.Orthogonal)
    let expected = if times.Contains(-1) then -1 else times.DefaultIfEmpty(0).Max()
    Solution().OrangesRotting(grid) = expected
