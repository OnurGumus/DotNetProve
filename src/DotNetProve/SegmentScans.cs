using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        // Split a sorted region at an arbitrary cursor. At most two
        // adjacent nodes are exposed. Either side can hide any positive
        // number of nodes. Folded interiors cannot be read or written.
        sealed class SegmentBuilder(LinkProgram program)
        {
            public readonly Dictionary<Val, Val> Edges = [];
            public Cond Guard = Cond.True;
            readonly Val[] first = Enumerable.Range(0, 6).Select(i => program.S.Fresh($"scan_first_{i}", 32)).ToArray();
            readonly Val[] last = Enumerable.Range(0, 6).Select(i => program.S.Fresh($"scan_last_{i}", 32)).ToArray();

            public void Reset()
            {
                program.segments.Clear();
                Edges.Clear();
                Guard = Cond.True;
            }

            public Val Add(Val next, bool folded = false)
            {
                int i = program.segments.Count;
                var id = Id((uint)i + 2);
                var end = folded ? last[i] : first[i];
                if (folded) Guard = program.S.And(Guard, program.Ordered(first[i], end));
                if (next != Nil) Guard = program.S.And(Guard, program.Ordered(end, program.segments[next].First));
                program.segments.Add(id, new Segment(first[i], end, folded));
                Edges[id] = next;
                return id;
            }

            public Val FromHead(int size) => size == 0 ? Nil : Add(size == 1 ? Nil : Add(Nil, folded: true));

            public (Val Left, Val Right) Split(int left, int right)
            {
                var successor = FromHead(right);
                var cursor = left == 0 ? Sentinel : Add(successor);
                Edges[Sentinel] = left switch
                {
                    0 => successor,
                    1 => cursor,
                    _ => Add(cursor, folded: true)
                };
                return (cursor, successor);
            }
        }

        void VerifyNestedSegments(string node, int key, Instruction inner, Instruction outer)
        {
            keyField = key;
            paired = true; // signed key comparisons
            int Index(int pc) => code.FindIndex(x => x.Pc == pc);
            int Cut(int start, int branch)
            {
                if (start <= 0 || code[start - 1].Code is not (Br or Br_s)) throw Bad(branch);
                int target = Index(code[start - 1].Target);
                return target > start && target <= branch ? target : throw Bad(branch);
            }
            header = Index(outer.Target);
            condition = code.IndexOf(outer);
            test = Cut(header, condition);
            int innerStart = Index(inner.Target);
            int back = code.IndexOf(inner);
            int scan = Cut(innerStart, back);
            if (back >= test || code[innerStart..(back + 1)].Select(Store).OfType<int>().Distinct().ToArray()
                is not [var slot]) throw new Unsupported("expected one moving cursor in the inner traversal");
            SegmentLoopEntry(node, movingTail: false);

            Path Start(Val head, Dictionary<Val, Val> edges, Cond guard) =>
                new(guard, new(S, id => edges.GetValueOrDefault(id, Nil)))
                {
                    Slots = new(initialLocals) { [Input] = head }, PausedAt = test
                };
            List<Path> Step(Path st) => Run(st, st.PausedAt, code.Count, null, SegmentOp,
                test, innerCut: scan, innerBranch: back);

            void Sample(int[] keys)
            {
                example = $"keys [{string.Join(",", keys)}]";
                segments.Clear();
                var edges = new Dictionary<Val, Val>();
                Val head = Nil;
                foreach (int k in keys.Reverse())
                {
                    var id = Id((uint)segments.Count + 2);
                    var value = Smt.Const((uint)k, 32);
                    segments[id] = new(value, value, false);
                    edges[id] = head;
                    head = id;
                }
                var current = Start(head, edges, Cond.True);
                var seen = new HashSet<string>();
                for (int i = 0; i < 128; i++)
                {
                    string state = current.PausedAt + "/" +
                        string.Join(",", current.Slots.OrderBy(p => p.Key).Select(p => $"{p.Key}={p.Value.K}")) +
                        "/" + string.Join(",", segments.Keys.Append(Sentinel).Select(id => current.Heap.Read(id).K));
                    if (!seen.Add(state))
                    {
                        Check(Cond.True, Cond.False, current.PausedAt, "repeats a loop state without terminating");
                        return;
                    }
                    if (Step(current) is not [var next]) return;
                    if (next.Result != null) { Partition(next); return; }
                    current = next;
                }
            }
            int[][] examples = [[], [0], [1, 0], [0, 1], [0, 0], [2, 0, 1], [int.MinValue, 1, int.MaxValue, 1]];
            foreach (var keys in examples)
            {
                Sample(keys);
                if (failed) return;
            }
            example = null;

            // The remaining input is disjoint from the sorted output. Its
            // first node is exposed and the rest is an opaque, unsorted
            // region. Only the head can be consumed in this outer step.
            var builder = new SegmentBuilder(this);
            for (int pending = 0; pending <= 2; pending++)
            for (int left = 0; left <= 2; left++)
            for (int right = 0; right <= 2; right++)
            {
                builder.Reset();
                var (at, successor) = builder.Split(left, right);
                var head = pending == 0 ? Nil : builder.Add(Nil);
                var rest = pending == 2 ? Id(100) : Nil;
                if (head != Nil) builder.Edges[head] = rest;
                var entry = Start(head, builder.Edges, builder.Guard);
                entry.Frame = HeapFrame.Start(segments);
                proof._bodyPaths.Add(entry.Guard);

                void Finish(Path st)
                {
                    if (st.Result != null)
                    {
                        Check(st.Guard, rest == Nil ? Cond.True : Cond.False, st.ReturnedAt, "unprocessed input on return");
                        Partition(st);
                        return;
                    }
                    // Re-establish the same partition with one fewer
                    // unprocessed node. Check ownership including the
                    // detached head, independently of the order proof.
                    bool progress = head != Nil && st.Get(Input) == rest &&
                        initialLocals.All(p => st.Get(p.Key) == p.Value);
                    Check(st.Guard, progress ? Cond.True : Cond.False, test, "remaining input must shrink by one node");
                    st.Result = st.Heap.Read(Sentinel);
                    st.ReturnedAt = test;
                    Partition(st);
                }

                var original = entry.Heap;
                foreach (var start in Step(entry))
                {
                    if (start.Result != null || start.PausedAt == test) { Finish(start); continue; }
                    if (head == Nil || start.Get(slot) != Sentinel || start.Heap != original)
                        throw new Unsupported("expected an unchanged sorted region at the start of the scan");

                    // Induct on distance from the sentinel. The sorted
                    // prefix ends at a key no greater than the pending key.
                    // All other locals and edges retain their entry values.
                    var bound = at == Sentinel ? Cond.True : Ordered(segments[at].Last, segments[head].First);
                    var cut = start.Copy(S.And(start.Guard, bound));
                    cut.PausedAt = scan;
                    cut.Slots[slot] = at;
                    foreach (var next in Step(cut))
                    {
                        if (next.Result != null || next.PausedAt == test) { Finish(next); continue; }
                        bool progress = successor != Nil && next.Get(slot) == successor && next.Heap == start.Heap &&
                            start.Slots.All(p => p.Key == slot || next.Get(p.Key) == p.Value);
                        Check(next.Guard, progress ? Ordered(segments[successor].Last, segments[head].First) : Cond.False,
                            scan, "scan must advance one node and preserve the ordered prefix");
                    }
                }
            }
        }
    }
}
