using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        // A token owns either one exposed node or an arbitrary nonempty
        // sorted chain. Its logical successor is the link of its LAST
        // node. Only the verifier may follow that edge on a folded chain.
        sealed record Segment(Val First, Val Last, bool Folded) : HeapSummary;
        readonly Dictionary<Val, Segment> segments = [];
        static Val Sentinel => Id(1);
        int keyField, tailSlot;
        Dictionary<int, Val> initialLocals = [];

        // Validate the allocation and its constructor before introducing
        // a fresh, initially unlinked identity. No user code is skipped.
        int Allocation(string node)
        {
            int i = code.FindIndex(x => x.Code == Newobj);
            if (i < 0 || i >= header) throw Bad(0);
            Callee Resolve(Instruction x) => proof.world.Resolve(method.M, MetadataTokens.EntityHandle(x.Operand));
            var ctor = Resolve(code[i]);
            if (ctor.Def is not { } def || def.M != method.M || !IsCtor(def) || DeclaringType(def) != node)
                throw Bad(i);
            var body = proof.NodeBody(def);
            if (body is not [{ Argument: 0 }, { Code: ILOpCode.Call } init, .., { Code: Ret }] ||
                Resolve(init) is not { Key: "System.Object::.ctor()Void" } parent) throw Bad(i);
            proof.RequireFrameworkMember(parent);
            if (i == 0 && ctor.Sig.ParameterTypes.IsEmpty && body.Count == 3) return i;
            if (i == 2 && IntLiteral(code[0]) == 0 && code[1].Code == Ldnull &&
                ctor.Sig.ParameterTypes is ["Int32", var type] && type == node &&
                body is [_, _, { Argument: 0 }, { Argument: 1 }, { Code: Stfld } key,
                    { Argument: 0 }, { Argument: 2 }, { Code: Stfld } next, _] &&
                key.Operand == keyField && next.Operand == link) return i;
            throw Bad(i);
        }

        bool SegmentOp(Path st, Instruction x)
        {
            if (recursive && RecursiveSegmentOp(st, x)) return true;
            if (IntLiteral(x) is int k)
            {
                st.Stack.Add(Smt.Const((uint)k, 32));
                return true;
            }
            if (x.Code is not (Ldfld or Stfld)) return false;
            int at = code.IndexOf(x);
            var value = x.Code == Stfld ? st.Pop() : null;
            if (x.Operand != link && (x.Operand != keyField || value != null)) throw Bad(at);
            var id = st.Pop();
            if (id == Nil)
            {
                Check(st.Guard, Cond.False, at, "dereferences null");
                st.Guard = Cond.False;
                return true;
            }
            if (id != Sentinel && (!segments.TryGetValue(id, out var part) || part.Folded))
                throw new Unsupported("field access inside an abstract list segment");
            if (value != null) st.Heap = st.Heap.Write(id, value);
            else if (x.Operand == link) st.Stack.Add(st.Heap.Read(id));
            else st.Stack.Add(id == Sentinel ? Smt.Const(0, 32) : segments[id].First);
            return true;
        }

        Cond Ordered(Val a, Val b) => S.Compare("bvsle", a, b);

        // Consume each token exactly once. At a return this checks the
        // whole result. At the loop cut the prefix stops at the carried
        // tail, whose outgoing edge is not part of the prefix.
        void Partition(Path st, HashSet<Val>? remaining = null)
        {
            int at = st.Result == null ? test : st.ReturnedAt;
            var unused = st.Frame?.Live.Keys.ToHashSet() ?? segments.Keys.ToHashSet();
            bool Chain(Val head, Val stop, Val? previous, bool suffix)
            {
                for (var p = head; p != Nil; p = st.Heap.Read(p))
                {
                    if (!unused.Remove(p)) return false;
                    if (suffix && !remaining!.Remove(p)) return false;
                    var part = st.Frame == null ? segments[p] : (Segment)st.Frame.Summary(p)!;
                    if (previous != null)
                        Check(st.Guard, Ordered(previous, part.First), at, "keys out of order");
                    previous = part.Last;
                    if (p == stop) return !part.Folded;
                }
                return stop == Nil;
            }

            bool Valid()
            {
                if (st.Result != null) return Chain(st.Result, Nil, null, false);
                foreach (var slot in initialLocals.Keys)
                    if (slot != tailSlot && st.Get(slot) != Sentinel) return false;
                var tail = st.Get(tailSlot);
                var a = st.Get(Input);
                var b = st.Get(Second);
                Val? last = null;
                if (tail != Sentinel)
                {
                    if (tail == Nil || !Chain(st.Heap.Read(Sentinel), tail, null, false)) return false;
                    last = segments[tail].Last;
                }
                var loose = st.Heap.Read(tail);
                if (loose != Nil && (tail == Sentinel || loose != a && loose != b)) return false;
                return Chain(a, Nil, last, true) && Chain(b, Nil, last, true);
            }
            Check(st.Guard, Valid() && unused.Count == 0 ? Cond.True : Cond.False, at,
                "missing, repeated or foreign node");
            // The new suffixes draw only from the old suffixes. Leaving
            // even one token behind strictly decreases their total length.
            if (st.Result == null && remaining!.Count == 0)
                Check(st.Guard, Cond.False, at, "no decrease in remaining length");
        }

        Path SegmentState(Val a, Val b, Val tail, Dictionary<Val, Val> edges, Cond guard)
        {
            var st = PairFrame(a, b, new(S, id => edges.GetValueOrDefault(id, Nil)), guard);
            if (!recursive)
                foreach (var slot in initialLocals.Keys)
                    st.Slots[slot] = slot == tailSlot ? tail : Sentinel;
            return st;
        }

        void SampleSegments(int[] leftKeys, int[] rightKeys)
        {
            segments.Clear();
            var edges = new Dictionary<Val, Val>();
            Val Chain(int[] keys)
            {
                Val head = Nil;
                foreach (int k in keys.Reverse())
                {
                    var id = Id((uint)segments.Count + 2);
                    var key = Smt.Const((uint)k, 32);
                    segments.Add(id, new(key, key, false));
                    edges[id] = head;
                    head = id;
                }
                return head;
            }
            example = $"keys [{string.Join(",", leftKeys)}], [{string.Join(",", rightKeys)}]";
            var st = SegmentState(Chain(leftKeys), Chain(rightKeys), Sentinel, edges, Cond.True);
            if (recursive)
            {
                activeFrames.Clear();
                sampleCalls = 0;
                if (RunSampleFrame(st) is { } result) Partition(result);
                return;
            }
            var seen = new HashSet<string>();
            for (int step = 0; step <= segments.Count + 1; step++)
            {
                var state = string.Join(",", st.Slots.OrderBy(p => p.Key).Select(p => $"{p.Key}={p.Value.K}"))
                    + "/" + string.Join(",", segments.Keys.Append(Sentinel).Select(id => st.Heap.Read(id).K));
                if (!seen.Add(state))
                {
                    Check(st.Guard, Cond.False, test, "repeats a loop state without terminating");
                    return;
                }
                if (Run(st, test, code.Count, null, SegmentOp, test) is not [var next]) return;
                if (next.Result != null)
                {
                    Partition(next);
                    return;
                }
                st = next;
            }
        }

        void SegmentLoopEntry(string node, bool movingTail = true)
        {
            int allocation = Allocation(node);
            // Establish the empty partition. The linear prologue can
            // only copy references. Infer the moving local from stores.
            var start = new Path(Cond.True, new(S, _ => Nil)) { Stack = [Sentinel] };
            int jump = header - 1;
            if (jump <= allocation || code[jump].Code is not (Br or Br_s) || code[jump].Target != code[test].Pc ||
                code[(allocation + 1)..jump].Any(x => !x.LoadsLocal && !x.StoresLocal && x.Code != Dup) ||
                Run(start, allocation + 1, jump, false) is not [var entry]) throw Bad(0);
            initialLocals = entry.Slots;
            if (!movingTail) return;
            if (initialLocals.Keys.Where(s => code.Skip(header).Any(x => Store(x) == s)).ToArray() is not [var moving])
                throw new Unsupported("expected one moving output cursor");
            tailSlot = moving;
        }

        void PrepareSegments(string node, int key)
        {
            paired = true;
            keyField = key;
            ReadLoopCut();
            recursive = header < 0 && code.Any(SelfCall);
            if (!recursive) SegmentLoopEntry(node);
        }

        public void VerifySegments(string node, int key)
        {
            PrepareSegments(node, key);
            int[][] samples = [[], [0], [-1], [1], [0, 0], [-1, 1], [int.MinValue, 0, int.MaxValue]];
            foreach (var a in samples)
            foreach (var b in samples)
            {
                SampleSegments(a, b);
                if (failed) return;
            }
            // Probe literal thresholds in either argument. This only
            // improves witnesses. The symbolic check still admits every key.
            foreach (int k in code.Skip(Math.Max(0, header)).Select(IntLiteral).OfType<int>().Distinct())
            {
                SampleSegments([k], [0]);
                if (failed) return;
                SampleSegments([0], [k]);
                if (failed) return;
            }
            example = null;
            ProveSegments();
        }

        void ProveSegments()
        {
            // Exhaust the shapes at the cut. 2 means at least two,
            // with the unexposed part represented by a folded segment.
            var builder = new SegmentBuilder(this);
            for (int prefix = 0; prefix <= (recursive ? 0 : 2); prefix++)
            for (int left = 0; left <= 2; left++)
            for (int right = 0; right <= 2; right++)
            {
                builder.Reset();
                var a = builder.FromHead(left);
                var b = builder.FromHead(right);
                var edges = builder.Edges;
                var guard = builder.Guard;
                if (recursive)
                {
                    proof._bodyPaths.Add(guard);
                    var entry = SegmentState(a, b, Sentinel, edges, guard);
                    entry.Frame = HeapFrame.Start(segments);
                    foreach (var path in Run(entry, 0, code.Count, true, SegmentOp))
                        Partition(path);
                    continue;
                }
                var remaining = segments.Keys.ToHashSet();
                var (tail, _) = builder.Split(prefix, 0);
                guard = builder.Guard;
                if (prefix != 0)
                {
                    foreach (var head in new[] { a, b })
                        if (head != Nil) guard = S.And(guard, Ordered(segments[tail].Last, segments[head].First));
                }
                proof._bodyPaths.Add(guard);
                foreach (var loose in new[] { Nil, a, b }.Distinct())
                {
                    if (prefix == 0 && loose != Nil) continue;
                    edges[tail] = loose;
                    var state = SegmentState(a, b, tail, edges, guard);
                    foreach (var path in Run(state, test, code.Count, null, SegmentOp, test))
                        Partition(path, new(remaining));
                }
            }
        }
    }
}
