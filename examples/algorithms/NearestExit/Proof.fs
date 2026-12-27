module LeetCode.NearestExit.Proof

[<Prove; NoThrow; NoOverflow>]
let ShortestExit (maze: char[][]) (entrance: int[]) =
    Prove.Assume(Prove.Maze(maze, entrance, 100, 100))
    Solution().NearestExit(maze, entrance) = Prove.NearestBoundary(maze, entrance)
