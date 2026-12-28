using System.Collections.Generic;
using System.Linq;

static class EdgeLists
{
    // Count edges pointing towards the root. Keep the destination
    // as the label in both lists and append the reverse entry first.
    static int Incoming(int n, int[][] edges)
    {
        var rows = new List<(int, int)>[n];
        for (int i = 0; i < n; i++) rows[i] = new();
        foreach (var e in edges)
        {
            rows[e[1]].Add((e[0], e[1]));
            rows[e[0]].Add((e[1], e[1]));
        }
        var stack = new Stack<(int, int)>();
        stack.Push((0, -1));
        int sum = 0;
        while (stack.TryPop(out var pair))
        {
            var (u, parent) = pair;
            foreach (var (v, destination) in rows[u])
            {
                if (v == parent) continue;
                if (destination == u) sum++;
                stack.Push((v, u));
            }
        }
        return sum;
    }

    static int Toward(int[][] edges, int[] parent) => edges.Count(e => parent[e[0]] == e[1]);
    static int Away(int[][] edges, int[] parent) => edges.Count(e => parent[e[1]] == e[0]);

    [Prove, NoThrow, NoOverflow]
    static bool IncomingEdges(int n, int[][] edges)
    {
        Prove.Assume(Prove.IsTree(n, edges, 10000));
        return Incoming(n, edges) == Toward(edges, Prove.TreeParents(n, edges, 0));
    }

    [ProveFails("wrong edge count")]
    static bool OppositeDirection(int n, int[][] edges)
    {
        Prove.Assume(Prove.IsTree(n, edges, 10000));
        return Incoming(n, edges) == Away(edges, Prove.TreeParents(n, edges, 0));
    }
}
