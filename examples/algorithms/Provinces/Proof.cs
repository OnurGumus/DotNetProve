#if PROOF
static class Proof
{
    /// <summary>After considering one edge, reachability includes its endpoint exactly when old or adjacent.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool FrontierEdge(int edge, bool visited)
    {
        Prove.Assume(edge == 0 || edge == 1);
        return (visited || Solution.Expand(edge, visited)) == (visited || edge == 1) &&
            (visited == false || Solution.Expand(edge, visited) == false);
    }
}
#endif
