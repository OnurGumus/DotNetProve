#if PROOF
static class Proof
{
    [Prove, NoThrow, NoOverflow]
    static bool CountComponents(int[][] edges)
    {
        Prove.Assume(Prove.UndirectedMatrix(edges, 200));
        return new Solution().FindCircleNum(edges) == Prove.ComponentCount(edges);
    }
}
#endif
