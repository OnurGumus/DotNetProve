sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        // Short executions can give witnesses, never a positive verdict.
        // The reference relaxes all edges simultaneously, independently of
        // the implementation's queue ordering and neighbour operations.
        void ReplayDistances(DistanceLoop loop, DistanceQuery query)
        {
            bool single = query.Single;
            int target = query.Passable, source = query.Sources ?? target;
            int wall = single && target != '+' ? '+' : Enumerable.Range(0, 3).First(i => i != target && i != source);
            static Unsupported Invalid() => new("cannot replay the distance traversal");
            static int Read(Val v) => unchecked((int)(v.K ?? throw Invalid()));
            foreach (var shape in new[] { "S..", ".S.", "S#.", "S.S", "S/./.", "S./..", ".../.S./...",
                "###/#S#/###", "##./.S./###", "S", ".", "#" })
            {
                var rows = shape.Split('/');
                int h = rows.Length, w = rows[0].Length;
                if (h > query.Rows || w > query.Cols || single && shape.Count(x => x == 'S') != 1) continue;
                string cells = string.Concat(rows);
                int n = cells.Length, start = cells.IndexOf('S');
                int[] grid = cells.Select(x => x == '#' ? wall : x == 'S' ? source : target).ToArray();
                bool[] seen = new bool[n];
                int[] distances = cells.Select(x => x == 'S' ? 0 : n).ToArray();
                var indices = Enumerable.Range(0, n);
                for (int pass = 1; pass < n; ++pass)
                {
                    var before = (int[])distances.Clone();
                    foreach (int i in indices.Where(i => cells[i] == '.'))
                    foreach (int j in indices)
                        if (Math.Abs(i / w - j / w) + Math.Abs(i % w - j % w) == 1)
                            distances[i] = Math.Min(distances[i], before[j] + 1);
                }
                int expected = single
                    ? indices.Where(i => i != start && (i / w == 0 || i % w == 0 || i / w == h - 1 || i % w == w - 1))
                        .Select(i => distances[i]).DefaultIfEmpty(n).Min()
                    : distances.Where((_, i) => cells[i] == '.').DefaultIfEmpty(0).Max();
                if (expected == n) expected = -1;
                example = $"grid {h}x{w} [{string.Join(",",grid)}]" + (single ? $", source ({start / w},{start % w})" : "");
                var queue = new Queue<Val>();
                int left = 0, last = 0, answer = -1;
                Path Step(Wave phase, int y, int x, int d)
                {
                    int i = (uint)y < h && (uint)x < w ? y * w + x : -1;
                    var point = new Point(Scalar(h), Scalar(w), Scalar(y), Scalar(x), Scalar(d),
                        Scalar(i < 0 ? wall : grid[i]), Scalar(i >= 0 && seen[i] ? 1 : 0), Scalar(left), Scalar(last));
                    if (DistanceStep(loop, single, phase, point, Cond.True) is not [{ Guard.K: true } path]) throw Invalid();
                    if (phase is Wave.Seed or Wave.Visit)
                    {
                        left = Read(path.Get(LeftSlot)); last = Read(path.Get(TimeSlot));
                        if (i >= 0)
                        {
                            grid[i] = Read(path.Get(Tile));
                            seen[i] = Read(path.Get(SeenTile)) != 0;
                        }
                    }
                    return path;
                }
                void Dispatch(Path path, bool visit)
                {
                    foreach (var item in path.Pending.Reverse())
                    {
                        if (visit)
                        {
                            var loc = Parts(item);
                            Dispatch(Step(Wave.Visit, Read(loc[0]), Read(loc[1]), Read(loc[2])), false);
                        }
                        else queue.Enqueue(item);
                    }
                }
                if (single) Dispatch(Step(Wave.Seed, start / w, start % w, 0), true);
                else foreach (int i in indices) Dispatch(Step(Wave.Seed, i / w, i % w, 0), false);
                int? result = null;
                int pops = 0;
                while (answer == -1 && queue.TryDequeue(out var item))
                {
                    if (++pops > 4 * n) throw Invalid();
                    var loc = Parts(item);
                    var path = Step(Wave.Pop, Read(loc[0]), Read(loc[1]), Read(loc[2]));
                    Dispatch(path, true);
                    if (path.Result != null) { result = Read(path.Result); break; }
                    if (loop.Answer >= 0) answer = Read(path.Get(loop.Answer));
                }
                int actual = result ?? Read(Step(Wave.Finish, 0, 0, answer).Result!);
                if (actual == expected) continue;
                Check(Cond.True, Cond.False, loop.Exit, $"wrong distance, expected {expected}, returned {actual}");
                return;
            }
        }
    }
}
