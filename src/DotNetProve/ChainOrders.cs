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
            List<Interval> Clip(List<Interval> parts, int count, bool keep, bool end)
            {
                string remaining = count.ToString();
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
                        return Clip(Build(source), count, keep, end);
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

        public void VerifyOrder(ChainOrder order)
        {
            recursive = code.Any(SelfCall);
            if (!recursive && order is ChainImage(0, var skip, var backwards))
            {
                VerifyLinear(skip, backwards);
                return;
            }
            ReadLoopCut();
            if (recursive && header >= 0) throw new Unsupported("combine a chain projection with either a walk or recursion");
            // Bound the size of the formula before expanding shared
            // subexpressions for concrete witness search.
            const string n = "in_prefixLength";
            S.Defs.Append("(declare-const in_prefixLength Int)\n(declare-const walk_step Int)\n(declare-const chain_probe Int)\n");
            var intervals = Intervals(order, "1", "(+ in_prefixLength 1)");
            var live = new Dictionary<int, int>();
            SampleOrder(order, live);
            if (failed) return;
            if (header >= 0 && code.Take(condition + 1).Any(x => x.Code == Stfld))
                throw new Unsupported("expected a read-only walk before rearranging chain segments");
            example = null;
            nullId = Identity("0");
            var probe = Identity("chain_probe");
            var expected = new OrderMap(this, intervals).At(probe);
            var domain = S.Name($"(and (>= {n} 0) (<= 1 chain_probe {n}))");
            Check(domain, expected.Unique, 0, "a snapshot node occurs more than once");
            if (recursive)
                Check(domain, expected.Included, 0, "a recursive summary must account for every input node");

            Val Original(Val id) => Identity($"(ite (< {id.Smt} {n}) (+ {id.Smt} 1) 0)");
            Val Read(Path st, Val id) => st.Written ? st.Heap.Read(id) : Original(id);
            bool Execute(Path st, Instruction x)
            {
                int at = code.IndexOf(x);
                if (instance && x.Code == Ldarg_0) st.Stack.Add(Receiver);
                else if (SelfCall(x))
                {
                    if (st.Written) throw new Unsupported("a recursive call after changing node links");
                    var child = st.Pop();
                    if (instance) st.Pop(receiver: true);
                    RequireStep(st, S.Name($"(and (> {n} 0) (or (= {child.Smt} 0) (and (< 1 {child.Smt}) (<= {child.Smt} {n}))))"),
                        at, "self-call must receive a strict suffix");
                    string start = S.Term("Int", $"(ite (= {child.Smt} 0) (+ {n} 1) {child.Smt})");
                    var suffix = new OrderMap(this, Intervals(order, start, $"(+ {n} 1)"));
                    // A complete permutation of the suffix fixes all its
                    // outgoing links. Earlier identities retain their links.
                    st.Heap = new(S, id => Identity($"(ite (< {id.Smt} {start}) {Original(id).Smt} {suffix.At(id).Next.Smt})"));
                    st.Written = true;
                    st.Stack.Add(suffix.At(child).Head);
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

            VerifyDistances(false, Execute, (st, exact) =>
            {
                Check(st.Guard, Eq(st.Result!, expected.Head), st.ReturnedAt, "wrong result head");
                Check(S.And(st.Guard, expected.Included), Eq(Read(st, probe), expected.Next),
                    st.ReturnedAt, "wrong successor or non-null tail");
            }, liveLengths: live);
        }

        // Ordinary LINQ over a concrete chain is independent of the
        // interval encoding. Samples also propose strides for the walk.
        static IEnumerable<Val> ConcreteOrder(ChainOrder order, int size)
        {
            var input = Enumerable.Range(1, size).Select(i => Id((uint)i));
            IEnumerable<Val> Expected(ChainOrder value) => value switch
            {
                ChainImage(0, var skip, var reverse) => reverse ? input.Skip(skip).Reverse() : input.Skip(skip),
                ChainReverse(var source) => Expected(source).Reverse(),
                ChainJoin(var a, var b) => Expected(a).Concat(Expected(b)),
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
