/// <summary>LeetCode 399. Represent each known ratio as a directed edge and add its reciprocal.</summary>
public class Solution
{
    /// <summary>An unknown name has no ratio, even to itself. A known name divided by itself is one.</summary>
    internal static int Initial(bool known, bool same) => !known ? -1 : same ? 1 : 0;

    /// <summary>Multiply along a path. Consistency lets the search stop at the first path found.</summary>
    public double[] CalcEquation(IList<IList<string>> equations, double[] values, IList<IList<string>> queries)
    {
        var graph = new Dictionary<string, List<(string, double)>>();
        void Add(string a, string b, double ratio)
        {
            if (!graph.TryGetValue(a, out var edges)) graph[a] = edges = new();
            edges.Add((b, ratio));
        }
        for (int i = 0; i < values.Length; i++)
        {
            var e = equations[i];
            Add(e[0], e[1], values[i]);
            Add(e[1], e[0], 1.0 / values[i]);
        }
        double Query(IList<string> q)
        {
            int answer = Initial(graph.ContainsKey(q[0]) && graph.ContainsKey(q[1]), q[0] == q[1]);
            if (answer != 0) return answer;
            var seen = new HashSet<string> { q[0] };
            var queue = new Queue<(string, double)>();
            queue.Enqueue((q[0], 1.0));
            while (queue.TryDequeue(out var item))
            {
                var (name, product) = item;
                foreach (var (next, ratio) in graph[name])
                {
                    if (!seen.Add(next)) continue;
                    if (next == q[1]) return product * ratio;
                    queue.Enqueue((next, product * ratio));
                }
            }
            return -1;
        }
        return queries.Select(Query).ToArray();
    }
}
