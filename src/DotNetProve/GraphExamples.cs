sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        // Only a completed concrete traversal can refute the comparison.
        // Compute the reference independently by transitive closure.
        void ReplayGraph(GraphScan scan, GraphResult result, int limit)
        {
            bool matrix = result == GraphResult.Components;
            static Unsupported UnsupportedReplay() => new("cannot replay graph traversal");
            static int Read(Val v) => unchecked((int)(v.K ?? throw UnsupportedReplay()));
            foreach (int n in new[] { 3, 2, 1 })
            foreach (int shape in new[] { 0, 1, 2, 3 })
            {
                if (n > limit) continue;
                var rows = new int[n][];
                var reach = new bool[n, n];
                for (int u = 0; u < n; u++)
                {
                    reach[u, u] = true;
                    bool Adjacent(int v) => shape switch
                    {
                        0 => matrix ? Math.Abs(u - v) <= 1 : v == u + 1,
                        1 => u == v,
                        2 => matrix ? u == v || u + v == 1 : u == v + 1,
                        _ => true
                    };
                    var row = new List<int>();
                    for (int v = 0; v < n; v++)
                    {
                        bool edge = Adjacent(v);
                        reach[u, v] |= edge;
                        if (matrix) row.Add(edge ? 1 : 0);
                        else if (edge) row.Add(v);
                    }
                    rows[u] = row.ToArray();
                }
                for (int k = 0; k < n; k++)
                for (int u = 0; u < n; u++)
                for (int v = 0; v < n; v++) reach[u, v] |= reach[u, k] && reach[k, v];

                example = "graph [" + string.Join(",", rows.Select(r => "[" + string.Join(",", r) + "]")) + "]";
                var seen = new bool[n];
                var work = new Stack<int>();
                int count = matrix ? 0 : scan.CountsReached ? 1 : n - 1, pops = 0;
                Path Step(Phase phase, int u, int v, int edge)
                {
                    var point = new GraphPoint(Scalar(n), Scalar(u), Scalar(v), Scalar(edge), phase);
                    if (GraphStep(scan, point, Cond.True, Scalar(count), seen[v]) is not [{ Guard.K: true } path])
                        throw UnsupportedReplay();
                    count = Read(path.Get(scan.Total));
                    return path;
                }

                for (int seed = 0; seed < (matrix ? n : 1); seed++)
                {
                    if (matrix) Step(Phase.Seed, seed, seed, 0);
                    if (seen[seed]) continue;
                    seen[seed] = true;
                    work.Push(seed);
                    while (work.TryPop(out int u))
                    {
                        if (++pops > 4 * n || (uint)u >= n) throw UnsupportedReplay();
                        for (int j = 0; j < rows[u].Length; j++)
                        {
                            int v = matrix ? j : rows[u][j];
                            var step = Step(Phase.Edge, u, v, matrix ? rows[u][j] : 1);
                            seen[v] = Read(step.Get(Marked)) != 0;
                            foreach (var item in step.Pending.Reverse()) work.Push(Read(item));
                        }
                    }
                }
                int actual = Read(Step(Phase.Return, 0, 0, 0).Result!);
                var vertices = Enumerable.Range(0, n);
                int expected = result switch
                {
                    GraphResult.All => vertices.All(v => reach[0, v]) ? 1 : 0,
                    GraphResult.Count => vertices.Count(v => reach[0, v]),
                    _ => vertices.Count(u => !Enumerable.Range(0, u).Any(v => reach[u, v]))
                };
                if (actual == expected) continue;
                Check(Cond.True, Cond.False, scan.Finish, $"wrong graph result, expected {expected}, returned {actual}");
                return;
            }
        }
    }
}
