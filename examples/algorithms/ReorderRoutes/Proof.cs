#if PROOF
static class Proof
{
    [Prove, NoThrow, NoOverflow]
    static bool MinimumReversals(int n, int[][] edges)
    {
        Prove.Assume(Prove.OrientedTree(n, edges, 50000));
        return new Solution().MinReorder(n, edges) == Prove.ReversalsToRoot(n, edges, 0);
    }
}
#endif
