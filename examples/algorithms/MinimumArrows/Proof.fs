module LeetCode.MinimumArrows.Proof

/// Moving a shot right to the earliest end preserves each later balloon that the original shot hit.
[<Prove; NoThrow; NoOverflow>]
let RightmostShot (start: int) (early: int) (late: int) (point: int) =
    Prove.Assume(early <= late && point <= early)
    Solution.Misses(start, early) = (early < start) &&
        (start > point || not (Solution.Misses(start, early)) && early <= late)

[<Prove; NoThrow; NoOverflow>]
let MinimumShots (ranges: int[][]) =
    Prove.Assume(Prove.Intervals(ranges, 100000))
    Prove.PackingAndCover(ranges, IntervalBounds.Closed,
        Solution().FindMinArrowShots(ranges))
