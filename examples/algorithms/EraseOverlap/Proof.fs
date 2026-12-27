module LeetCode.EraseOverlap.Proof

open System.Diagnostics.Contracts

[<ProofProjection; System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let private FromIntervals (starts: int[], ends: int[], points: int[], groups: int[], j: int) =
    Solution().EraseOverlapIntervals(Prove.RowsByEnd(starts, ends, points, groups, j))

/// Replacing a retained interval by an earlier finish preserves every possible next choice.
[<Prove; NoThrow; NoOverflow>]
let EarlierFinish (start: int) (early: int) (late: int) =
    Prove.Assume(early <= late)
    Solution.Compatible(start, early) = (early <= start) && (not (Solution.Compatible(start, late)) || Solution.Compatible(start, early))

/// Check an arbitrary position in the sequence of consecutive groups.
[<Prove; NoThrow; NoOverflow>]
let FewestRemovals (starts: int[]) (ends: int[]) (j: int) =
    Prove.Modifies(starts, 0, 0)
    Prove.Modifies(ends, 0, 0)
    let n = starts.Length
    Prove.Assume(1 <= n && n <= 100000 && ends.Length = n && not (obj.ReferenceEquals(starts, ends)))
    Prove.Assume(Contract.ForAll(0, n, fun i -> starts[i] < ends[i]))
    Prove.Assume(Contract.ForAll(1, n, fun i -> ends[i - 1] <= ends[i]))
    Prove.Assume(0 <= j && j < n)
    let points = Array.zeroCreate<int> n
    let groups = Array.zeroCreate<int> n
    let result = FromIntervals(starts, ends, points, groups, j)
    let count = groups[n - 1]
    1 <= count && count <= n && result = starts.Length - count &&
        points[0] = ends[0] && groups[0] = 1 &&
        (starts[j] < points[j] && points[j] <= ends[j]) &&
        (j = 0 ||
            (groups[j] = groups[j - 1] && points[j] = points[j - 1]) ||
                (int64 groups[j] = int64 groups[j - 1] + 1L &&
                    starts[j] >= points[j - 1] && points[j] = ends[j]))
