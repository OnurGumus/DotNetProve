/// <summary>LeetCode 1466. Root the underlying undirected tree at zero and charge outward edges.</summary>
public class Solution
{
    /// <summary>Crossing a road from its original source points away from the capital.</summary>
    internal static int Cost(int parent, int source) => parent == source ? 1 : 0;

    /// <summary>Every subtree has a unique road to its parent. Its orientation is forced.</summary>
    public int MinReorder(int n, int[][] connections)
    {
        var graph = new List<(int, int)>[n];
        for (int i = 0; i < n; i++) graph[i] = new();
        foreach (var road in connections)
        {
            graph[road[0]].Add((road[1], road[0]));
            graph[road[1]].Add((road[0], road[0]));
        }
        var work = new Stack<(int, int)>();
        work.Push((0, -1));
        int total = 0;
        while (work.TryPop(out var item))
        {
            var (city, parent) = item;
            foreach (var (next, source) in graph[city])
            {
                if (next == parent) continue;
                total += Cost(city, source);
                work.Push((next, city));
            }
        }
        return total;
    }
}
