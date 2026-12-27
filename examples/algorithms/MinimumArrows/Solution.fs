namespace LeetCode.MinimumArrows

open System

/// LeetCode 452. Shoot the right endpoint of the earliest ending balloon still intact.
type Solution() =
    /// An endpoint hit counts. Shoot again only beyond the previous arrow.
    static member internal Misses(start: int, finish: int) = start > finish

    /// Sorting by the right endpoint makes the next decision depend on just one coordinate.
    member _.FindMinArrowShots(ranges: int[][]) =
        Array.sortInPlaceBy (fun (r: int[]) -> r[1]) ranges
        let mutable finish = ranges[0][1]
        let mutable answer = 1
        for i = 1 to ranges.Length - 1 do
            if Solution.Misses(ranges[i][0], finish) then
                finish <- ranges[i][1]
                answer <- answer + 1
        answer
