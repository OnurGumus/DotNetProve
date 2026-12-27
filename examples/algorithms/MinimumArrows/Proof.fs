module LeetCode.MinimumArrows.Proof

open System.Diagnostics.Contracts

/// Moving a shot right to the earliest end preserves each later balloon that the original shot hit.
[<Prove; NoThrow; NoOverflow>]
let RightmostShot (start: int) (early: int) (late: int) (point: int) =
    Prove.Assume(early <= late && point <= early)
    Solution.Misses(start, early) = (early < start) &&
        (start > point || not (Solution.Misses(start, early)) && early <= late)

/// Check an arbitrary position in the sequence of consecutive groups.
[<Prove; SeparateInputs; NoThrow; NoOverflow>]
let MinimumShots (starts: int[]) (ends: int[]) (j: int) (points: int[]) (groups: int64[]) =
    Prove.Modifies(starts, 0, 0)
    Prove.Modifies(ends, 0, 0)
    let n = starts.Length
    Prove.Assume(1 <= n && n <= 100000 && ends.Length = n)
    Prove.Assume(Contract.ForAll(0, n, fun i -> starts[i] < ends[i]))
    Prove.Assume(Contract.ForAll(1, n, fun i -> ends[i - 1] <= ends[i]))
    Prove.Assume(0 <= j && j < n)
    // The first endpoint and this recurrence uniquely define a trace for every input.
    Prove.Assume(points.Length = n && groups.Length = n)
    Prove.Assume(Contract.ForAll(0, n, fun i -> 1L <= groups[i] && groups[i] <= int64 n))
    Prove.Assume(points[0] = ends[0] && groups[0] = 1L)
    Prove.Assume(Contract.ForAll(1, n, fun i ->
        if starts[i] > points[i - 1] then points[i] = ends[i] && groups[i] = groups[i - 1] + 1L
        else points[i] = points[i - 1] && groups[i] = groups[i - 1]))
    let result = Solution.Scan(starts, ends)
    let count = int groups[n - 1]
    1 <= count && count <= n && result = count &&
        points[0] = ends[0] && groups[0] = 1L &&
        (starts[j] <= points[j] && points[j] <= ends[j]) &&
        (j = 0 ||
            (groups[j] = groups[j - 1] && points[j] = points[j - 1]) ||
                (groups[j] = groups[j - 1] + 1L &&
                    starts[j] > points[j - 1] && points[j] = ends[j]))

[<LoopProof("Scan")>]
let ScanLoop (starts: int[]) (ends: int[]) (i: int) (count: int) (finish: int) (j: int) (points: int[]) (groups: int64[]) =
    Prove.Invariant(1 <= i && i <= starts.Length && 1 <= count && count <= i)
    Prove.Invariant(points[0] = ends[0] && groups[0] = 1L)
    Prove.Invariant(points[i - 1] = finish && groups[i - 1] = int64 count && finish <= ends[i - 1])
    Prove.Invariant(j >= i || (starts[j] <= points[j] && points[j] <= ends[j]))
    Prove.Invariant(j = 0 || j >= i ||
        (groups[j] = groups[j - 1] && points[j] = points[j - 1]) ||
        (groups[j] = groups[j - 1] + 1L &&
            starts[j] > points[j - 1] && points[j] = ends[j]))
    int64 (starts.Length - i)
