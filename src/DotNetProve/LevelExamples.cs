using System.Collections.Immutable;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        // Counterexamples use real queue contents. Build the reference rows
        // independently by visiting the tree in preorder and bucketing by depth.
        void ReplayLevels(LevelQuery query, LevelLoop loop, Path begin,
            Func<Path, Val, List<Path>> beginRow, Func<Path, TreeCell, List<Path>> visit,
            Func<Path, List<Path>> endRow)
        {
            static Unsupported BadReplay() => new("cannot replay level traversal");
            static Path Single(List<Path> paths) =>
                paths is [{ Guard.K: true } path] ? path : throw BadReplay();
            static int Read(Val v) => unchecked((int)(v.K ?? throw BadReplay()));

            for (int n = 1; n <= Math.Min(3, query.Limit); ++n)
            foreach (var tree in Shapes(0, n))
            foreach (int sample in new[] { 0, -1, 1, 2 })
            {
                var rows = new List<List<int>>();
                var preorder = new List<string>();
                var cells = new Dictionary<Val, TreeCell>();
                uint count = 0;
                Val Build(SampleTree? t, int depth)
                {
                    if (t == null) { preorder.Add("_"); return Nil; }
                    var id = Id(++count);
                    int value = Math.Clamp(sample == 2 ? t.Value : sample, query.Low, query.High);
                    preorder.Add(value.ToString());
                    if (depth == rows.Count) rows.Add([]);
                    rows[depth].Add(value);
                    cells.Add(id, new(Scalar(value), Build(t.Left, depth + 1), Build(t.Right, depth + 1)));
                    return id;
                }
                var queue = new Queue<Val>();
                queue.Enqueue(Build(tree, 0));
                example = $"preorder [{string.Join(",", preorder)}]";
                var output = new List<int>();
                var path = begin.Copy(Cond.True);
                int pops = 0;
                while (queue.Count > 0)
                {
                    path = Single(beginRow(path, Scalar(queue.Count)));
                    if (Enters(loop, path).K != true) throw BadReplay();
                    do
                    {
                        if (++pops > 16 || !queue.TryDequeue(out var id) || !cells.TryGetValue(id, out var cell))
                            throw BadReplay();
                        path = Single(visit(path, cell));
                        foreach (var child in path.Pending.Reverse()) queue.Enqueue(child);
                        path.Pending = ImmutableStack<Val>.Empty;
                        if (path.Slots.Remove(Emit, out var v)) output.Add(Read(v));
                    } while (Read(path.Get(Again)) != 0);
                    path.Slots.Remove(Again);
                    path = Single(endRow(path));
                }
                if (query.Winner == null)
                {
                    var expected = rows.Select(row => query.Map == RowOperation.First ? row[0] : row[^1]).ToArray();
                    if (!output.SequenceEqual(expected))
                        Check(Cond.True, Cond.False, loop.Test,
                            $"wrong level values, expected [{string.Join(",", expected)}], returned [{string.Join(",", output)}]");
                }
                else
                {
                    var sums = rows.Select(r => r.Sum()).ToArray();
                    int expected = Array.IndexOf(sums, query.Winner == RowOperation.Max ? sums.Max() : sums.Min()) + 1;
                    int actual = Read(path.Get(loop.Result));
                    if (actual != expected)
                        Check(Cond.True, Cond.False, loop.Test, $"wrong level index, expected {expected}, returned {actual}");
                }
                if (failed) return;
            }
        }
    }
}
