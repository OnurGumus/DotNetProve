#if PROOF
static class Proof
{
    [Prove, NoThrow, NoOverflow]
    static bool AllReachable(IList<IList<int>> edges)
    {
        Prove.Assume(Prove.AdjacencyLists(edges, 1000));
        return new Solution().CanVisitAllRooms(edges) == Prove.ReachesAll(edges, 0);
    }
}
#endif
