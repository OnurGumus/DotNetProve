using System.Collections.Generic;

static class GraphQueries
{
    // Return the size of the closure, including the starting vertex.
    // All updates are inline here.
    static int Audience(IList<IList<int>> forwarding)
    {
        var reached = new bool[forwarding.Count];
        var pending = new Stack<int>();
        reached[0] = true;
        pending.Push(0);
        int recipients = 1;
        while (pending.TryPop(out int sender))
            foreach (int recipient in forwarding[sender])
                if (!reached[recipient])
                {
                    reached[recipient] = true;
                    pending.Push(recipient);
                    ++recipients;
                }
        return recipients;
    }

    [Prove, NoThrow, NoOverflow]
    static bool AudienceSize(IList<IList<int>> graph)
    {
        Prove.Assume(Prove.IsAdjacencyList(graph, 4000));
        return Audience(graph) == Prove.ReachableFrom(graph, 0).Count;
    }

    [ProveFails("skipped: expected a search starting at vertex zero")]
    static bool DifferentSource(IList<IList<int>> graph)
    {
        Prove.Assume(Prove.IsAdjacencyList(graph, 4000));
        return Audience(graph) == Prove.ReachableFrom(graph, 1).Count;
    }

    // This agrees on all replay graphs. Only the symbolic check can
    // detect that the final comparison loses information.
    static int Capped(IList<IList<int>> graph)
    {
        var seen = new bool[graph.Count];
        var stack = new Stack<int>();
        stack.Push(0);
        seen[0] = true;
        int size = 1;
        while (stack.TryPop(out int u))
            foreach (int v in graph[u])
                if (!seen[v])
                {
                    seen[v] = true;
                    stack.Push(v);
                    size++;
                }
        return size > 3 ? 3 : size;
    }

    [ProveFails("skipped: node induction: wrong graph result")]
    static bool LimitedCount(IList<IList<int>> graph)
    {
        Prove.Assume(Prove.IsAdjacencyList(graph, 4000));
        return Capped(graph) == Prove.ReachableFrom(graph, 0).Count;
    }

    // Search only non-edges. The connected three-vertex path separates
    // this from the intended search.
    static int Complement(int[][] links)
    {
        int n = links.Length;
        var visited = new bool[n];
        var todo = new Stack<int>();
        int groups = 0;
        for (int i = 0; i < n; i++)
        {
            groups += visited[i] ? 0 : 1;
            if (visited[i]) continue;
            visited[i] = true;
            todo.Push(i);
            while (todo.TryPop(out int u))
                for (int v = 0; v < n; ++v)
                    if (links[u][v] == 0 && !visited[v])
                    {
                        visited[v] = true;
                        todo.Push(v);
                    }
        }
        return groups;
    }

    [ProveFails("wrong graph result, expected 1, returned 2")]
    static bool AbsentEdges(int[][] graph)
    {
        Prove.Assume(Prove.IsUndirectedMatrix(graph, 80));
        return Complement(graph) == Prove.ComponentCount(graph);
    }
}
