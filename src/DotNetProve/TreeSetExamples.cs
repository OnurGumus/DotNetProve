sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        // Execute the same IL on small, fully materialized trees before
        // induction. Only these runs produce concrete counterexamples.
        readonly List<Val> sampleNodes = [];
        readonly Dictionary<Val, TreeCell> sampleCells = [];
        int sampleCallLimit;

        Val SampleLeaf()
        {
            var id = Id((uint)sampleNodes.Count + 1);
            sampleNodes.Add(id);
            sampleCells[id] = new(Smt.Const(0, 32), Nil, Nil);
            return id;
        }

        void SampleTreeCall(Path st, Val node, Val key, int at)
        {
            if (++sampleCalls > sampleCallLimit)
            {
                st.Guard = Cond.False;
                return;
            }
            string frame = $"{node.K},{key.K}/" + string.Join(",", sampleNodes.Select(id =>
                $"{st.Keys!.Read(id).K}:{st.Heap.Read(id).K}:{st.Right!.Read(id).K}"));
            if (!activeFrames.Add(frame))
            {
                Check(st.Guard, Cond.False, at, "repeats a recursive call without progress");
                st.Guard = Cond.False;
                return;
            }
            var entry = PairFrame(node, key, st.Heap, st.Guard);
            entry.Right = st.Right;
            entry.Keys = st.Keys;
            if (UpdatePaths(entry) is [var result])
            {
                st.Stack.Add(result.Result!);
                st.Heap = result.Heap;
                st.Right = result.Right;
                st.Keys = result.Keys;
            }
            else st.Guard = Cond.False;
            activeFrames.Remove(frame);
        }

        static IEnumerable<SampleTree?> Shapes(int first, int size)
        {
            if (size == 0) yield return null;
            for (int i = 0; i < size; i++)
                foreach (var a in Shapes(first, i))
                foreach (var b in Shapes(first + i + 1, size - i - 1))
                    yield return new(first + i, a, b);
        }

        void CheckConcreteTree(Path path, IEnumerable<int> expected)
        {
            var visited = new HashSet<Val>();
            var keys = new List<int>();
            bool Visit(Val id)
            {
                if (id == Nil) return true;
                if (!visited.Add(id) || !Visit(path.Heap.Read(id))) return false;
                keys.Add(unchecked((int)path.Keys!.Read(id).K!.Value));
                return Visit(path.Right!.Read(id));
            }
            if (!Visit(path.Result!))
                Check(path.Guard, Cond.False, path.ReturnedAt, "shared or cyclic result");
            else if (!keys.SequenceEqual(expected))
                Check(path.Guard, Cond.False, path.ReturnedAt,
                    $"expected [{string.Join(",", expected)}], returned [{string.Join(",", keys)}] in order");
        }

        void SampleTreeSets(bool negate, bool ordered)
        {
            void Test(SampleTree? tree, int requested)
            {
                sampleNodes.Clear();
                activeFrames.Clear();
                sampleCalls = 0;
                sampleCells.Clear();
                var expected = new SortedSet<int>();
                var preorder = new List<string>();
                Val Build(SampleTree? t)
                {
                    if (t == null)
                    {
                        preorder.Add("_");
                        return Nil;
                    }
                    var id = Id((uint)sampleNodes.Count + 1);
                    sampleNodes.Add(id);
                    expected.Add(t.Value);
                    preorder.Add(t.Value.ToString());
                    sampleCells[id] = new(Smt.Const((uint)t.Value, 32), Build(t.Left), Build(t.Right));
                    return id;
                }
                var input = Build(tree);
                sampleCallLimit = 2 * sampleNodes.Count + 4;
                string action = keyOperation.ToString().ToLowerInvariant();
                example = $"preorder [{string.Join(",", preorder)}], {action} {requested}";
                var entry = new Path(Cond.True, new(S, id => sampleCells[id].Left))
                {
                    Right = new(S, id => sampleCells[id].Right), Keys = new(S, id => sampleCells[id].Key),
                    Slots = new() { [Input] = input, [Second] = Smt.Const((uint)requested, 32) }
                };
                if (booleanQuery)
                {
                    var paths = WalkEntry(entry, TreeSetOp);
                    for (int k = 0; k <= sampleNodes.Count && paths is [{ Result: null } head]; k++)
                        paths = WalkBlock(head, test, TreeSetOp);
                    if (paths is [{ Result: not null } result])
                        CheckQueryResult(result, expected.Contains(requested) != negate ? Cond.True : Cond.False,
                            Smt.Const((uint)requested, 32));
                    return;
                }
                if (keyOperation == KeyOperation.Add) expected.Add(requested);
                else expected.Remove(requested);
                if (UpdatePaths(entry) is not [var path]) return;
                CheckConcreteTree(path, expected);
            }

            for (int n = 0; n <= 4; n++)
            foreach (var t in Shapes(-n / 2, n))
            for (int k = -n / 2 - 1; k <= n - n / 2; k++)
            {
                Test(t, k);
                if (failed) return;
            }
            if (!ordered)
            {
                Test(new(0, new(1), new(-1)), 1);
                if (failed) return;
                Test(new(0, new(0), new(0)), 0);
                if (failed) return;
            }
            foreach (int key in new[] { int.MinValue, 0, int.MaxValue })
            {
                Test(new(0, new(int.MinValue), new(int.MaxValue)), key);
                if (failed) return;
            }
        }
    }
}
