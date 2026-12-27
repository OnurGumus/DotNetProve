/// <summary>LeetCode 1466. Charge an edge once if it points from parent to child.</summary>
public class Solution
{
    public int MinReorder(int n, int[][] connections)
    {
        var graph = new List<(int, int)>[n];
        for (int i = 0; i < n; i++) graph[i] = new();
        for (int i = 0; i < connections.Length; i++)
        {
            var edge = connections[i];
            graph[edge[0]].Add((edge[1], 1));
            graph[edge[1]].Add((edge[0], 0));
        }

        var work = new Stack<(int, int)>();
        work.Push((0, -1));
        int total = 0;
        while (work.Count > 0)
        {
            var (city, parent) = work.Pop();
            var roads = graph[city];
            for (int j = 0; j < roads.Count; j++)
            {
                var (next, cost) = roads[j];
                if (next == parent) continue;
                total += cost;
                work.Push((next, city));
            }
        }
        return total;
    }
}
