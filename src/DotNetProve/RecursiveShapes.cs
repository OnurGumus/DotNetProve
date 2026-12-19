using System.Collections.Immutable;
using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        // Unfold one node. Each present link owns an arbitrary nonempty
        // child structure. Its summary describes all remaining levels.
        // Parent identity is retained outside every recursive call.
        sealed record RootCase<T>(Val Root, ImmutableArray<Val> Children,
            Dictionary<Val, T> Parts, Cond Guard) where T : HeapSummary
        {
            public T? Part(int index) => Parts.GetValueOrDefault(Children[index]);
            public HeapFrame Open() => HeapFrame.Start(Parts, retained: Root == Nil ? 0 : 1);
        }

        IEnumerable<RootCase<T>> Unfold<T>(T[] summaries, Func<int, T, Cond>? valid = null) where T : HeapSummary
        {
            // Bound only the number of presence combinations, never depth.
            if (summaries.Length is < 1 or > MaxTreeLinks)
                throw new Unsupported("expected one to eight recursive fields");
            for (int mask = -1; mask < 1 << summaries.Length; mask++)
            {
                var children = ImmutableArray.CreateBuilder<Val>(summaries.Length);
                var parts = new Dictionary<Val, T>();
                var guard = Cond.True;
                for (int i = 0; i < summaries.Length; i++)
                {
                    var id = mask < 0 || (mask & (1 << i)) == 0 ? Nil : Id((uint)i + 2);
                    children.Add(id);
                    if (id == Nil) continue;
                    parts.Add(id, summaries[i]);
                    if (valid != null) guard = S.And(guard, valid(i, summaries[i]));
                }
                yield return new(mask < 0 ? Nil : Id(1), children.MoveToImmutable(), parts, guard);
            }
        }

        // Source[i] names the original slot now at i, at every node
        // of this region. Repeated visits compose permutations, including
        // visits via aliases after the parent has rearranged its links.
        sealed record Layout(ImmutableArray<int> Source) : HeapSummary
        {
            public Layout Then(int[] order) => new([.. order.Select(i => Source[i])]);
        }

        List<Path> LayoutPaths(Val current, ImmutableArray<Val> children, int[] fields, HeapFrame? frame,
            Action<Path, Val, int> call)
        {
            var entry = new Path(Cond.True, new(S, _ => Nil))
            {
                Frame = frame, Children = children, Slots = new() { [Input] = current }
            };
            bool Step(Path st, Instruction x)
            {
                if (instance && x.Code == Ldarg_0) st.Stack.Add(Receiver);
                else if (SelfCall(x))
                {
                    var child = st.Pop();
                    if (instance) st.Pop(receiver: true);
                    call(st, child, code.IndexOf(x));
                }
                else if (x.Code is Ldfld or Stfld)
                {
                    int i = Array.IndexOf(fields, x.Operand);
                    if (i < 0) throw Bad(code.IndexOf(x));
                    var value = x.Code == Stfld ? st.Pop() : null;
                    var owner = st.Pop();
                    if (owner == Nil || owner != current)
                    {
                        if (st.Frame == null) st.Guard = Cond.False; // Abandon this replay.
                        else RequireStep(st, Cond.False, code.IndexOf(x), owner == Nil ?
                            "dereferences null" : "field access outside the current tree root");
                    }
                    else if (value == null) st.Stack.Add(st.Children[i]);
                    else st.Children = st.Children.SetItem(i, value);
                }
                else return false;
                return true;
            }
            return Run(entry, 0, code.Count, true, Step);
        }

        // Recheck a candidate mismatch on real nodes. Start with leaf
        // children. A single grandchild in a moved slot distinguishes
        // different permutations. Execute the IL of every call again.
        void ReplayLayout(RootCase<Layout> shape, int[] fields, int[] order, Val? parent = null, int slot = 0)
        {
            var leaf = Enumerable.Repeat(Nil, fields.Length).ToImmutableArray();
            var original = shape.Parts.Keys.ToDictionary(id => id, _ => leaf);
            if (shape.Root != Nil) original[shape.Root] = shape.Children;
            if (parent != null)
            {
                var grandchild = Id((uint)fields.Length + 2);
                original[parent] = leaf.SetItem(slot, grandchild);
                original[grandchild] = leaf;
            }
            var heap = new Dictionary<Val, ImmutableArray<Val>>(original);
            int calls = 0;
            Path? Visit(Val current)
            {
                if (++calls > 512) return null;
                void Call(Path st, Val child, int at)
                {
                    // Only replay strict descents. The current node's
                    // pending stores cannot be observed by a descendant.
                    if (current == Nil || child != Nil && child.K <= current.K ||
                        Visit(child) is not { } result) st.Guard = Cond.False;
                    else st.Stack.Add(result.Result!);
                }
                var links = current == Nil ? leaf : heap[current];
                if (LayoutPaths(current, links, fields, null, Call) is not [var path]) return null;
                if (current != Nil) heap[current] = path.Children;
                return path;
            }
            if (Visit(shape.Root) is not { } end) return;
            string Edges(ImmutableArray<Val> edges) => "[" + string.Join(",", edges.Select(v => v.K)) + "]";
            example = $"root {shape.Root.K}, child IDs {Edges(shape.Children)} (0 is null)";
            if (parent != null) example += $", node {parent.K} children {Edges(original[parent])}";
            Check(Cond.True, Eq(end.Result!, shape.Root), end.ReturnedAt, "wrong tree root");
            foreach (var (id, before) in original.OrderBy(p => p.Key.K))
            {
                var expected = order.Select(i => before[i]).ToImmutableArray();
                if (!heap[id].SequenceEqual(expected))
                    Check(Cond.True, Cond.False, end.ReturnedAt,
                        $"node {id.K} expected {Edges(expected)}, got {Edges(heap[id])}");
            }
            example = null;
        }

        public void VerifyTree(int[] fields, int[] order)
        {
            recursive = true;
            void Call(Path st, Val child, int at)
            {
                if (st.Frame!.Transform<Layout>(child, prior => prior.Then(order)) is { } next)
                {
                    st.Frame = next;
                    st.Stack.Add(child);
                }
                else RequireStep(st, Cond.False, at, "self-call must receive a strict subtree");
            }
            var initial = new Layout([.. Enumerable.Range(0, fields.Length)]);
            foreach (var shape in Unfold(Enumerable.Repeat(initial, fields.Length).ToArray()))
            {
                proof._bodyPaths.Add(shape.Guard);
                foreach (var result in LayoutPaths(shape.Root, shape.Children, fields, shape.Open(), Call))
                {
                    int end = result.ReturnedAt;
                    if (result.Result != shape.Root || !result.Children.SequenceEqual(order.Select(i => shape.Children[i])))
                    {
                        ReplayLayout(shape, fields, order);
                        if (failed) return;
                        Check(result.Guard, Cond.False, end, "wrong tree root or child links");
                    }
                    foreach (var id in shape.Parts.Keys)
                    {
                        var actual = (Layout)result.Frame!.Summary(id)!;
                        int i = 0;
                        while (i < order.Length && actual.Source[i] == order[i]) i++;
                        if (i == order.Length) continue;
                        ReplayLayout(shape, fields, order, id, order[i]);
                        if (failed) return;
                        Check(result.Guard, Cond.False, end, "wrong subtree permutation");
                    }
                }
            }
        }
    }
}
