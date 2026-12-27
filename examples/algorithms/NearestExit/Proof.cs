#if PROOF
static class Proof
{
    [Prove, NoThrow, NoOverflow]
    static bool ShortestExit(char[][] maze, int[] entrance)
    {
        Prove.Assume(Prove.Maze(maze, entrance, 100, 100));
        return new Solution().NearestExit(maze, entrance) == Prove.NearestBoundary(maze, entrance);
    }
}
#endif
