namespace LeetCode.EraseOverlap

open System

/// LeetCode 435. Keep the earliest finishing interval that fits after the previous choice.
type Solution() =
    /// Touching endpoints are allowed. Keeping one more interval saves one removal.
    static member internal Compatible(start: int, finish: int) = start >= finish

    static member internal Scan(starts: int[], ends: int[]) =
        let mutable finish = ends[0]
        let mutable count = 1
        let mutable i = 1
        while i < starts.Length do
            if Solution.Compatible(starts[i], finish) then
                finish <- ends[i]
                count <- count + 1
            i <- i + 1
        starts.Length - count

    /// Sorting by the right endpoint makes the next decision depend on just one coordinate.
    member _.EraseOverlapIntervals(ranges: int[][]) =
        Array.sortInPlaceBy (fun (r: int[]) -> r[1]) ranges
        let starts = Array.map (fun (r: int[]) -> r[0]) ranges
        let ends = Array.map (fun (r: int[]) -> r[1]) ranges
        Solution.Scan(starts, ends)
