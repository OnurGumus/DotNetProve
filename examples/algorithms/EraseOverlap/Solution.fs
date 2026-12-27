namespace LeetCode.EraseOverlap

open System

/// LeetCode 435. Keep the earliest finishing interval that fits after the previous choice.
type Solution() =
    /// Touching endpoints are allowed. Keeping one more interval saves one removal.
    static member internal Compatible(start: int, finish: int) = start >= finish

#if PROOF
    static member internal Scan(starts: int[], ends: int[], points: int[], groups: int[], j: int) =
#else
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
        Array.sortInPlaceBy (fun (r: int[]) -> r[1]) ranges
        let starts = Array.map (fun (r: int[]) -> r[0]) ranges
        let ends = Array.map (fun (r: int[]) -> r[1]) ranges
#if PROOF
        Solution.Scan(starts, ends, Array.zeroCreate starts.Length, Array.zeroCreate starts.Length, 0)
#else
        Solution.Scan(starts, ends)
#endif
