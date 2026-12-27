namespace LeetCode.MinimumArrows

open System

/// LeetCode 452. Shoot the right endpoint of the earliest ending balloon still intact.
type Solution() =
    /// An endpoint hit counts. Shoot again only beyond the previous arrow.
    static member internal Misses(start: int, finish: int) = start > finish

    static member internal Scan(starts: int[], ends: int[]) =
        let mutable finish = ends[0]
        let mutable count = 1
        let mutable i = 1
        while i < starts.Length do
            if Solution.Misses(starts[i], finish) then
                finish <- ends[i]
                count <- count + 1
            i <- i + 1
        count

    /// Sorting by the right endpoint makes the next decision depend on just one coordinate.
    member _.FindMinArrowShots(ranges: int[][]) =
        Array.sortInPlaceBy (fun (r: int[]) -> r[1]) ranges
        let starts = Array.map (fun (r: int[]) -> r[0]) ranges
        let ends = Array.map (fun (r: int[]) -> r[1]) ranges
        Solution.Scan(starts, ends)
