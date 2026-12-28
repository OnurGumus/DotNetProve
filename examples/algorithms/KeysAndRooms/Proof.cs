#if PROOF
using System.Collections.Generic;

static class Proof
{
    /// <summary>Only the selected room becomes reachable, and a second key never schedules it again.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool FirstKey(bool[] seen, int room, int i)
    {
        Prove.Assume(0 <= room && room < seen.Length && seen.Length <= 1000);
        Prove.Assume(0 <= i && i < seen.Length);
        bool old = seen[i], fresh = !seen[room];
        bool first = Solution.Discover(seen, room);
        return first == fresh && seen[room] && (i == room || seen[i] == old) &&
            !Solution.Discover(seen, room);
    }

    /// <summary>Conserve the partition into processed, pending and locked rooms at each key.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool WorkPartition(bool[] seen, int key, int processed, int pending, int left)
    {
        Prove.Assume(0 <= key && key < seen.Length && seen.Length <= 1000);
        Prove.Assume(0 <= processed && processed <= seen.Length && 0 <= pending && pending <= seen.Length);
        Prove.Assume(processed + pending >= 1 && left == seen.Length - processed - pending && left >= 0);
        Prove.Assume(seen[key] || left > 0);
        bool fresh = !seen[key];
        int remaining = Solution.Unlock(seen, key, left);
        int queued = pending + (remaining != left ? 1 : 0);
        return seen[key] && ((remaining != left) == fresh) && remaining >= 0 &&
            processed + queued + remaining == seen.Length &&
            ((remaining == 0) == (processed + queued == seen.Length));
    }

    [Prove, NoThrow, NoOverflow]
    static bool ReachAll(IList<IList<int>> graph)
    {
        Prove.Assume(Prove.IsAdjacencyList(graph, 1000));
        return new Solution().CanVisitAllRooms(graph) == (Prove.ReachableFrom(graph, 0).Count == graph.Count);
    }
}
#endif
