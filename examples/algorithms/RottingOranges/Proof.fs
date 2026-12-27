module LeetCode.RottingOranges.Proof

[<Prove; NoThrow; NoOverflow>]
let InfectionTime (grid: int[][]) =
    Prove.Assume(Prove.SourceGrid(grid, 10, 10))
    Prove.CoverTime(grid) = Solution().OrangesRotting(grid)
