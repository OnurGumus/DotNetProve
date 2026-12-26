namespace LeetCode.EraseOverlap

open System

/// LeetCode 435. Keep the earliest finishing interval that fits after the previous choice.
type Solution() =
    /// Touching endpoints are allowed. Keeping one more interval saves one removal.
    static member internal Compatible(start: int, finish: int) = start >= finish

    /// Sorting by the right endpoint makes the next decision depend on just one coordinate.
    member _.EraseOverlapIntervals(ranges: int[][]) =
        Array.sortInPlaceBy (fun (r: int[]) -> r[1]) ranges
        let mutable finish = ranges[0][1]
        let mutable answer = ranges.Length - 1
        for i = 1 to ranges.Length - 1 do
            if Solution.Compatible(ranges[i][0], finish) then
                finish <- ranges[i][1]
                answer <- answer - 1
        answer
