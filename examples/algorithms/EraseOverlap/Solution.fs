namespace LeetCode.EraseOverlap

open System

/// LeetCode 435. Keep the earliest finishing interval that fits after the previous choice.
type Solution() =
    /// Touching endpoints are allowed. Keeping one more interval saves one removal.
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    static member internal Compatible(start: int, finish: int) = start >= finish

#if PROOF
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    static member internal Scan(starts: int[], ends: int[], points: int[], groups: int[], j: int) =
#else
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    static member internal Scan(starts: int[], ends: int[]) =
#endif
        let mutable finish = ends[0]
        let mutable count = 1
#if PROOF
        points[0] <- finish
        groups[0] <- count
#endif
        let mutable i = 1
        while i < starts.Length do
#if PROOF
            Prove.Invariant(1 <= i && i <= starts.Length && 1 <= count && count <= i)
            Prove.Invariant(points[0] = ends[0] && groups[0] = 1)
            Prove.Invariant(points[i - 1] = finish && groups[i - 1] = count && finish <= ends[i - 1])
            Prove.Invariant(j >= i || (starts[j] < points[j] && points[j] <= ends[j]))
            Prove.Invariant(j = 0 || j >= i ||
                (groups[j] = groups[j - 1] && points[j] = points[j - 1]) ||
                (int64 groups[j] = int64 groups[j - 1] + 1L &&
                    starts[j] >= points[j - 1] && points[j] = ends[j]))
            Prove.Modifies(points, 0, points.Length)
            Prove.Modifies(groups, 0, groups.Length)
            Prove.Decreases(int64 (starts.Length - i))
#endif
            if Solution.Compatible(starts[i], finish) then
                finish <- ends[i]
                count <- count + 1
#if PROOF
            points[i] <- finish
            groups[i] <- count
#endif
            i <- i + 1
        starts.Length - count

    /// Sorting by the right endpoint makes the next decision depend on just one coordinate.
    member _.EraseOverlapIntervals(ranges: int[][]) =
        let ends = Array.zeroCreate<int> ranges.Length
        let mutable i = 0
        while i < ranges.Length do
            ends[i] <- ranges[i][1]
            i <- i + 1
        Array.Sort<int, int[]>(ends, ranges)
        let starts = Array.zeroCreate<int> ranges.Length
        let mutable k = 0
        while k < ranges.Length do
            starts[k] <- ranges[k][0]
            k <- k + 1
        Solution.Scan(starts, ends
#if PROOF
            , Prove.Observation<int[]>(0), Prove.Observation<int[]>(1), Prove.Observation<int>(2)
#endif
        )
