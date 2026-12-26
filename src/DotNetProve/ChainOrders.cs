using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        // A half-open interval of original identities in either direction.
        // Endpoints are mathematical integers. Empty intervals are ordinary
        // values, including when a slice is longer than its input.
        readonly record struct Interval(string Lo, string Hi, bool Backwards);

        List<Interval> Intervals(ChainOrder order, string lo, string hi)
        {
            string Term(string expr) => S.Term("Int", expr);
            List<Interval> Clip(List<Interval> parts, string remaining, bool keep, bool end)
            {
                for (int i = 0; i < parts.Count; i++)
                {
                    int j = end ? parts.Count - i - 1 : i;
                    var (a, b, backwards) = parts[j];
                    string size = Term($"(- {b} {a})");
                    string used = Term($"(ite (< {remaining} {size}) {remaining} {size})");
                    remaining = Term($"(- {remaining} {used})");
                    bool low = end == backwards;
                    string split = Term(low ? $"(+ {a} {used})" : $"(- {b} {used})");
                    parts[j] = keep == low ? new(a, split, backwards) : new(split, b, backwards);
                }
                return parts;
            }

            int budget = 128;
            List<Interval> Build(ChainOrder expression)
            {
                if (--budget < 0) throw new Unsupported("too many snapshot operations");
                switch (expression)
                {
                    case ChainImage(0, var skip, var reverse):
                        var first = skip == 0 ? lo : Term($"(ite (< (+ {lo} {skip}) {hi}) (+ {lo} {skip}) {hi})");
                        return [new(first, hi, reverse)];
                    case ChainJoin(var left, var right):
                        return [.. Build(left), .. Build(right)];
                    case ChainReverse(var source):
                        return Build(source).AsEnumerable().Reverse()
                            .Select(p => p with { Backwards = !p.Backwards }).ToList();
                    case ChainSlice(var source, var count, var keep, var end):
                        return Clip(Build(source), count.ToString(), keep, end);
                    case ChainFraction(var source, var divisor, var keep):
                        return Clip(Build(source), Term($"(div (- {hi} {lo}) {divisor})"), keep, false);
                    default: throw BadNodeSpec();
                }
            }
            return Build(order);
        }

        // The link at the end of a segment goes to the first nonempty
        // segment following it. Entry and return use the same summary.
        sealed class OrderMap(LinkProgram program, List<Interval> parts)
        {
            public (Val Head, Val Next, Cond Included, Cond Unique) At(Val id)
            {
                var s = program.S;
                var head = program.nullId;
                var next = program.nullId;
                var included = Cond.False;
                var unique = Cond.True;
                for (int i = parts.Count - 1; i >= 0; i--)
                {
                    var (a, b, reverse) = parts[i];
                    var inside = s.Name($"(and (<= {a} {id.Smt}) (< {id.Smt} {b}))");
                    unique = s.And(unique, s.Not(s.And(included, inside)));
                    included = s.Or(included, inside);
                    string first = reverse ? $"(- {b} 1)" : a;
                    string last = reverse ? a : $"(- {b} 1)";
                    string step = reverse ? "-" : "+";
                    next = program.Identity($"(ite {inside.Smt} (ite (= {id.Smt} {last}) {head.Smt} ({step} {id.Smt} 1)) {next.Smt})");
                    head = program.Identity($"(ite (< {a} {b}) {first} {head.Smt})");
                }
                return (head, next, included, unique);
            }
        }

        Func<Val, (Val Head, Val Next, Cond Included, Cond Unique)> MapOrder(ChainOrder order, string lo, string hi)
        {
            if (order is ChainStride(var step, var offset))
            {
                Val Selected(string i) => Identity($"(ite (< {i} {hi}) {i} 0)");
                return id => (Selected($"(+ {lo} {offset})"), Selected($"(+ {id.Smt} {step})"),
                    S.Name($"(and (<= {lo} {id.Smt}) (< {id.Smt} {hi}) (= (mod (- {id.Smt} {lo}) {step}) {offset}))"),
                    Cond.True);
            }
            // Concatenating disjoint residue classes redirects just the
            // final link of the first class. Either class may be empty.
            if (order is ChainJoin(ChainStride a, ChainStride b) && a.Step == b.Step && a.Offset != b.Offset)
            {
                var left = MapOrder(a, lo, hi);
                var right = MapOrder(b, lo, hi);
                Val OrElse(Val x, Val y) => Identity($"(ite (= {x.Smt} 0) {y.Smt} {x.Smt})");
                return id =>
                {
                    var l = left(id);
                    var r = right(id);
                    var next = Identity($"(ite {l.Included.Smt} {OrElse(l.Next, r.Head).Smt} {r.Next.Smt})");
                    return (OrElse(l.Head, r.Head), next, S.Or(l.Included, r.Included), Cond.True);
                };
            }
            if (order is not AdjacentExchange) return new OrderMap(this, Intervals(order, lo, hi)).At;
            // Adjacent exchange is an involution on [lo,hi). Apply the
            // same map to find an identity's position and its successor.
            string At(string i) => S.Term("Int", $"(ite (>= {i} {hi}) 0 " +
                $"(ite (= (mod (- {i} {lo}) 2) 1) (- {i} 1) (ite (< (+ {i} 1) {hi}) (+ {i} 1) {i})))");
            return id =>
            {
                var position = At(id.Smt);
                return (Identity(At(lo)), Identity(At($"(+ {position} 1)")),
                    S.Name($"(and (<= {lo} {id.Smt}) (< {id.Smt} {hi}))"), Cond.True);
            };
        }

        public void VerifyOrder(ChainOrder order)
        {
            recursive = code.Any(SelfCall);
            bool increments = code.Any(x => x.Code is Add or Add_ovf);
            if (!recursive && !increments && order is ChainImage(0, var skip, var backwards))
            {
                VerifyLinear(skip, backwards);
                return;
            }
            ReadLoopCut();
            if (recursive && header >= 0) throw new Unsupported("combine a chain projection with either a walk or recursion");
            countedWalk = header >= 0 && increments;
            // Bound the size of the formula before expanding shared
            // subexpressions for concrete witness search.
            const string n = "in_prefixLength";
            S.Defs.Append("(declare-const in_prefixLength Int)\n(declare-const walk_step Int)\n(declare-const chain_probe Int)\n");
            var map = MapOrder(order, "1", "(+ in_prefixLength 1)");
            var live = new Dictionary<int, int>();
            SampleOrder(order, live);
            if (failed) return;
            example = null;
            nullId = Identity("0");
            var probe = Identity("chain_probe");
            var expected = map(probe);
            var domain = S.Name($"(and (>= {n} 0) (<= 1 chain_probe {n}))");
            Check(domain, expected.Unique, 0, "a snapshot node occurs more than once");
            if (recursive)
                Check(domain, expected.Included, 0, "a recursive summary must account for every input node");

            Val Original(Val id) => Identity($"(ite (< {id.Smt} {n}) (+ {id.Smt} 1) 0)");
            Val Read(Path st, Val id) => st.Written ? st.Heap.Read(id) : Original(id);
            bool Execute(Path st, Instruction x)
            {
                int at = code.IndexOf(x);
                if (countedWalk && CounterOperation(st, x)) return true;
                if (instance && x.Code == Ldarg_0) st.Stack.Add(Receiver);
                else if (SelfCall(x))
                {
                    if (st.Written) throw new Unsupported("a recursive call after changing node links");
                    var child = st.Pop();
                    if (instance) st.Pop(receiver: true);
                    RequireStep(st, S.Name($"(and (> {n} 0) (or (= {child.Smt} 0) (and (< 1 {child.Smt}) (<= {child.Smt} {n}))))"),
                        at, "self-call must receive a strict suffix");
                    string start = S.Term("Int", $"(ite (= {child.Smt} 0) (+ {n} 1) {child.Smt})");
                    var suffix = MapOrder(order, start, $"(+ {n} 1)");
                    // A complete permutation of the suffix fixes all its
                    // outgoing links. Earlier identities retain their links.
                    st.Heap = new(S, id => Identity($"(ite (< {id.Smt} {start}) {Original(id).Smt} {suffix(id).Next.Smt})"));
                    st.Written = true;
                    st.Stack.Add(suffix(child).Head);
                }
                else if (x.Code is Ldfld or Stfld && x.Operand == link)
                {
                    var value = x.Code == Stfld ? st.Pop() : null;
                    var id = st.Pop();
                    if (id.Width != -1 || value != null && value.Width != -1) throw Bad(at);
                    RequireStep(st, S.NonZero(id), at, "dereferences null");
                    if (value == null) st.Stack.Add(st.Heap.Read(id));
                    else
                    {
                        var previous = st.Written ? st.Heap : new HeapField(S, Original);
                        st.Heap = new(S, k => Identity($"(ite (= {k.Smt} {id.Smt}) {value.Smt} {previous.Read(k).Smt})"));
                        st.Written = true;
                    }
                }
                else return false;
                return true;
            }

            void PostOrder(Path st, bool exact)
            {
                Check(st.Guard, Eq(st.Result!, expected.Head), st.ReturnedAt, "wrong result head");
                Check(S.And(st.Guard, expected.Included), Eq(Read(st, probe), expected.Next),
                    st.ReturnedAt, "wrong successor or non-null tail");
            }

            if (countedWalk) VerifyCountedWalk(Original, Execute, PostOrder);
            else if (header >= 0 && code.Take(condition + 1).Any(x => x.Code == Stfld))
                VerifyChangingWalk(probe, domain, Original, Execute, PostOrder, order);
            else VerifyDistances(false, Execute, PostOrder, boundCursors: true, liveLengths: live);
        }

        // Unroll only the counter, never the input length. Every path
        // must return with the required links, including the untouched tail.
        bool countedWalk;
        bool CounterOperation(Path st, Instruction x)
        {
            if (IntLiteral(x) is int literal) st.Stack.Add(Smt.Const(unchecked((uint)literal), 32));
            else if (x.Code is Add or Add_ovf)
            {
                if (st.Pop() is not { Width: 32, K: ulong b } || st.Pop() is not { Width: 32, K: ulong a })
                    throw Bad(code.IndexOf(x));
                long sum = (long)unchecked((int)a) + unchecked((int)b);
                if (sum is < int.MinValue or > int.MaxValue)
                    throw new Unsupported("overflow in a counted chain walk");
                st.Stack.Add(Smt.Const(unchecked((uint)sum), 32));
            }
            else return false;
            return true;
        }

        void VerifyCountedWalk(Func<Val, Val> original, Func<Path, Instruction, bool> execute, Action<Path, bool> post)
        {
            proof._inputs.Add(("in_prefixLength", new Slot(64, 64, false), 64));
            var domain = S.Name("(>= in_prefixLength 0)");
            proof._bodyPaths.Add(domain);
            var input = new Path(domain, new(S, original)) { Slots = { [Input] = original(nullId) } };
            var pending = new Queue<Path>(WalkEntry(input, execute));
            int blocks = 0;
            while (pending.TryDequeue(out var path))
            {
                if (path.Result != null) post(path, true);
                else
                {
                    if (++blocks > 32) throw new Unsupported("unfinished counted chain walk");
                    foreach (var next in WalkBlock(path, test, execute)) pending.Enqueue(next);
                }
            }
        }

        // Reversal detaches [first, position). Filtering instead gives
        // each retained node before position its final successor. Other
        // links remain original, including those in the unread suffix.
        void VerifyChangingWalk(Val probe, Cond inHeap, Func<Val, Val> original,
            Func<Path, Instruction, bool> execute, Action<Path, bool> post, ChainOrder order)
        {
            var filter = order as ChainStride;
            var group = order is ChainJoin(ChainStride left, ChainStride) ? left : null;
            if (filter == null && group == null) ReadLoop();
            if (code.Take(header).Any(x => x.Code == Stfld))
                throw new Unsupported("expected unchanged links before the reversing walk");
            const string n = "in_prefixLength", position = "walk_step";
            var domain = S.Name($"(>= {n} 0)");
            proof._bodyPaths.Add(domain);
            var input = new Path(domain, new(S, original)) { Slots = new() { [Input] = original(nullId) } };
            var modified = code.GetRange(header, condition - header + 1).Select(Store).OfType<int>().ToHashSet();
            int step = group?.Step ?? filter?.Step ?? 1;
            var selected = filter == null && group == null ? null : MapOrder(order, "1", $"(+ {n} 1)");
            foreach (var entry in WalkEntry(input, execute))
            {
                if (entry.Result != null)
                {
                    post(entry, true);
                    continue;
                }
                string first = group != null ? "1" : filter != null ? (1 + filter.Offset).ToString() :
                    S.Term("Int", $"(ite (= {entry.Get(cursor).Smt} 0) (+ {n} 1) {entry.Get(cursor).Smt})");
                Val Reference(int slot, string at)
                {
                    // Each moving cursor advances by a group, keeping its
                    // initial offset. Check this proposal on every back edge.
                    if (group != null)
                    {
                        if (!modified.Contains(slot)) return entry.Get(slot);
                        string origin = entry.Get(slot).Smt;
                        var id = S.Term("Int", $"(+ {origin} (- {at} 1))");
                        return Identity($"(ite (and (> {origin} 0) (<= {id} {n})) {id} 0)");
                    }
                    if (filter == null && slot == cursor || filter != null && modified.Contains(slot))
                        return Identity($"(ite (<= {at} {n}) {at} 0)");
                    return modified.Contains(slot) ? Identity($"(ite (= {at} {first}) 0 (- {at} 1))") : entry.Get(slot);
                }
                Val Link(Val id, string at)
                {
                    var old = original(id);
                    if (selected != null)
                    {
                        var item = selected(id);
                        return Identity($"(ite (and {item.Included.Smt} (< {id.Smt} {at})) {item.Next.Smt} {old.Smt})");
                    }
                    return Identity($"(ite (and (<= {first} {id.Smt}) (< {id.Smt} {at})) " +
                        $"(ite (= {id.Smt} {first}) 0 (- {id.Smt} 1)) {old.Smt})");
                }

                void Invariant(Path st, string at)
                {
                    foreach (int slot in entry.Slots.Keys)
                        Check(st.Guard, Eq(st.Get(slot), Reference(slot, at)), test, "node cursor or saved alias");
                    Check(S.And(st.Guard, inHeap), Eq(st.Heap.Read(probe), Link(probe, at)), test, "link frame");
                }
                string limit = group != null ? n : $"(+ {n} {step})";
                Check(entry.Guard, S.Name($"(<= 1 {first} {limit})"), test, "invalid walk start");
                Invariant(entry, first);
                var range = S.Name($"(<= 1 {first} {position} {limit})");
                if (step > 1) range = S.And(range, S.Name($"(= (mod (- {position} {first}) {step}) 0)"));
                var head = new Path(S.And(entry.Guard, range), new(S, id => Link(id, position)))
                {
                    Written = true,
                    Slots = entry.Slots.Keys.ToDictionary(slot => slot, slot => Reference(slot, position))
                };
                foreach (var after in WalkBlock(head, test, execute))
                {
                    if (after.Result != null) post(after, false);
                    else
                    {
                        Check(after.Guard, S.Name($"(<= (+ {position} {step}) {limit})"), test, "remaining suffix must shrink");
                        Invariant(after, $"(+ {position} {step})");
                    }
                }
            }
        }

        // Ordinary LINQ over a concrete chain is independent of the
        // interval encoding. Samples also propose strides for the walk.
        static IEnumerable<Val> ConcreteOrder(ChainOrder order, int size)
        {
            var input = Enumerable.Range(1, size).Select(i => Id((uint)i));
            IEnumerable<Val> Expected(ChainOrder value) => value switch
            {
                ChainImage(0, var skip, var reverse) => reverse ? input.Skip(skip).Reverse() : input.Skip(skip),
                ChainStride(var step, var offset) => input.Where((_, i) => i % step == offset),
                AdjacentExchange => input.Select((item, i) => (i ^ 1) < size ? Id((uint)(1 + (i ^ 1))) : item),
                ChainReverse(var source) => Expected(source).Reverse(),
                ChainJoin(var a, var b) => Expected(a).Concat(Expected(b)),
                ChainFraction(var source, var divisor, true) => Expected(source).Take(size / divisor),
                ChainFraction(var source, var divisor, false) => Expected(source).Skip(size / divisor),
                ChainSlice(var source, var count, true, true) => Expected(source).TakeLast(count),
                ChainSlice(var source, var count, true, false) => Expected(source).Take(count),
                ChainSlice(var source, var count, false, true) => Expected(source).SkipLast(count),
                ChainSlice(var source, var count, false, false) => Expected(source).Skip(count),
                _ => throw BadNodeSpec()
            };
            return Expected(order);
        }

        void SampleOrder(ChainOrder order, Dictionary<int, int> live)
        {
            for (int size = 0; size <= 9 && !failed; size++)
            {
                example = $"chain of length {size}";
                int calls = 0;
                Path? Visit(Path entry)
                {
                    if (++calls > 32) return null;
                    bool Execute(Path st, Instruction x)
                    {
                        if (countedWalk && CounterOperation(st, x)) return true;
                        if (instance && x.Code == Ldarg_0) st.Stack.Add(Receiver);
                        else if (SelfCall(x))
                        {
                            var arg = st.Pop();
                            if (instance) st.Pop(receiver: true);
                            if (Visit(new(Cond.True, st.Heap) { Slots = new() { [Input] = arg } }) is not { } result)
                                st.Guard = Cond.False;
                            else
                            {
                                st.Heap = result.Heap;
                                st.Stack.Add(result.Result!);
                            }
                        }
                        else if (x.Code is Ldfld or Stfld && x.Operand == link)
                        {
                            var value = x.Code == Stfld ? st.Pop() : null;
                            var id = st.Pop();
                            RequireStep(st, S.NonZero(id), code.IndexOf(x), "dereferences null");
                            if (value == null) st.Stack.Add(st.Heap.Read(id));
                            else st.Heap = st.Heap.Write(id, value);
                        }
                        else return false;
                        return true;
                    }
                    var paths = WalkEntry(entry, Execute);
                    for (int step = 0; step <= size + 2 && paths is [var path]; step++)
                    {
                        if (path.Result != null) return path;
                        if (step > 0) ObserveRemaining(path, size, live);
                        var before = path.Copy(path.Guard);
                        paths = WalkBlock(path, test, Execute);
                        if (step == 0 && size == 9 && paths is [{ Result: null } next]) InferStrides(before, next);
                    }
                    return null;
                }
                if (Visit(Initial(Id((uint)size))) is not { } end) continue;
                var actual = end.Result!;
                foreach (var item in ConcreteOrder(order, size))
                {
                    Check(Cond.True, Eq(actual, item), end.ReturnedAt, "wrong node identity or order");
                    if (failed) return;
                    actual = end.Heap.Read(actual);
                }
                Check(Cond.True, Eq(actual, Nil), end.ReturnedAt, "wrong successor or non-null tail");
            }
        }
    }
}
