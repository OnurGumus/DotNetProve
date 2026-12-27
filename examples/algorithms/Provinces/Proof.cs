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

    /// <summary>After complete floods, a seed increments the count exactly at the minimum city of its component.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool ComponentMinimum(int start, int least, int groups, bool seen)
    {
        Prove.Assume(0 <= start && start < 200 && 0 <= least && least <= start);
        Prove.Assume(0 <= groups && groups <= start);
        Prove.Assume(seen == (least < start));
        int next = Solution.CountSeed(groups, seen);
        return next <= start + 1 && next - groups == (least == start ? 1 : 0);
    }

    /// <summary>An edge from a reached city discovers every adjacent city without crossing components.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool FloodClosure(int edge, bool visited, bool same)
    {
        Prove.Assume(edge == 0 || edge == 1);
        Prove.Assume(edge == 0 || same);
        bool pushed = Solution.Expand(edge, visited);
        return (edge != 1 || visited || pushed) && (!pushed || same && !visited);
    }

    [Prove, NoThrow, NoOverflow]
    static bool CountComponents(int[][] graph)
    {
        Prove.Assume(Prove.IsUndirectedMatrix(graph, 200));
        return new Solution().FindCircleNum(graph) == Prove.ComponentCount(graph);
    }
}
#endif
