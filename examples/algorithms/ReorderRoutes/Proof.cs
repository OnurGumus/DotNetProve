#if PROOF
static class Proof
{
    /// <summary>Exactly one of keeping and reversing the road leaves its source at the child.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool ForcedDirection(int parent, int child, int source, int flips)
    {
        Prove.Assume(parent != child && (source == parent || source == child));
        Prove.Assume(flips == 0 || flips == 1);
        return (Solution.Cost(parent, source) == flips) ==
            ((flips == 0 && source == child) || (flips == 1 && source == parent));
    }

    /// <summary>Scanning both orientations in a rooted tree charges each forced reversal once.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool EdgeAccounting(int total, int parent, int child, int source, int grandparent, int later)
    {
        Prove.Assume(0 <= total && total < 49999);
        Prove.Assume(parent != child && grandparent != child);
        Prove.Assume(source == parent || source == child);
        Prove.Assume(0 <= later && later <= 49999);
        int outward = Solution.Charge(total, parent, grandparent, child, source);
        int back = Solution.Charge(later, child, parent, parent, source);
        return back == later && outward <= 49999 &&
            outward - total == (source == child ? 0 : 1);
    }

    static int Outward(int[][] roads, int[] parent) =>
        System.Linq.Enumerable.Count(roads, road => parent[road[1]] == road[0]);

    [Prove, NoThrow, NoOverflow]
    static bool CountOutwardEdges(int n, int[][] roads)
    {
        Prove.Assume(Prove.IsTree(n, roads, 50000));
        return new Solution().MinReorder(n, roads) == Outward(roads, Prove.TreeParents(n, roads, 0));
    }
}
#endif
