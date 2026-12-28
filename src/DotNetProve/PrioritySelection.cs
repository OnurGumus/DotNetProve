using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // A counted reduction can keep the first and last groups of live
    // positions in separate queues. Infer roles from local uses only.
    // The initial contents and every transition must be checked in IL.
    Loop? PrioritySelection(Frame f, List<Instruction> code, int b)
    {
        if (!f.LocalSlots.Any(s => QueueModel.ForType(s.Type)?.Keyed == true) &&
            !f.ArgSlots.Any(s => QueueModel.ForType(s.Type)?.Keyed == true)) return null;
        int h = code.FindIndex(x => x.Pc == code[b].Target);
        if (h < 3 || code[h - 1].Code is not (Br or Br_s) || f.LocalRegion.Any(x => x >= 0) ||
            f.ArgRegion.Any(x => x >= 0) || !CountedLoop(f, code, h - 1, code[b], out int down) || down >= 0)
            return null;
        int t = code.FindIndex(x => x.Pc == code[h - 1].Target);
        if (t + 2 != b || ReadLoopLoad(f, code, t + 1) is not ({ Field: null } steps, var bound) ||
            bound != ScalarSlot("Int32")) return null;
        int round = code[t].Local;
        var loop = new Loop(code[h].Pc, code[h - 1], code[t].Pc, code[b].End, -1);
        if (code.Any(x => x != code[b] && x.Code.IsBranch() &&
            (x.Pc < loop.Header || x.Pc >= loop.Test ? ControlFlow.EntersLoop(x.Target, loop.Header, loop.Test, loop.Exit)
                : x.Target <= x.Pc || x.Target > loop.Test))) return null;
        List<LoopLoad> queues = [];
        List<int> edges = [];
        int total = -1, selected = -1;
        LoopLoad? source = null;
        for (int j = h; j < t; j++)
        {
            var x = code[j];
            if (x.Code is Starg or Starg_s or Ldarga or Ldarga_s || x.SwitchTargets != null ||
                x.LoadsLocal && !BlockRules.LocalSlot(x.Local, f.LocalSlots.Length)) return null;
            if (x.StoresLocal)
            {
                if (!BlockRules.LocalSlot(x.Local, f.LocalSlots.Length)) return null;
                var slot = f.LocalSlots[x.Local];
                if (slot == ScalarSlot("Int64")) total = x.Local;
                else if (slot != ScalarSlot("Int32")) return null;
                loop.Modified.Add((false, x.Local));
            }
            else if (x.Code == Ldelem_i4 && code[j - 1].LoadsLocal &&
                ReadLoopLoad(f, code, j - 2) is ({ Field: null } array, { Type: "array", Elem: "Int32" }))
                (source, selected) = (array, code[j - 1].Local);
            else if (QueueReceiver(f, code, j) is (var q, var model) && model.Keyed)
            {
                if (ReadLoopLoad(f, code, j) is not (_, { Type: { } type }) ||
                    FunctionalTypes(type) is not ["Int32", PairPriority]) return null;
                if (!queues.Contains(q)) queues.Add(q);
            }
            else if (x.LoadsLocal && x.Local != round && f.LocalSlots[x.Local] == ScalarSlot("Int32"))
            {
                if (!edges.Contains(x.Local)) edges.Add(x.Local);
            }
            else if (x.Code == Newobj)
            {
                var ctor = world.Resolve(f.Method.M, MetadataTokens.EntityHandle(x.Operand));
                if (ctor.Key != "System.ValueTuple`2::.ctor(!0,!1)Void") return null;
            }
            else if (!x.LoadsLocal && x.Argument < 0 && !x.Code.IsBranch() && IntLiteral(x) == null &&
                x.Code is not (Nop or Add or Add_ovf or Sub or Sub_ovf or Conv_i8 or Ldelem_i4 or Call or Callvirt)) return null;
        }
        edges.Remove(selected);
        if (queues.Count != 2 || edges.Count < 2 || total < 0 || selected < 0 || source is not { } values ||
            steps.Local && loop.Modified.Contains((false, steps.Index))) return null;
        // The empty-side check often reads the second queue first.
        // Try declaration order. Entry must prove which ranges they hold.
        queues.Sort((a, b) => a.Index.CompareTo(b.Index));
        loop.Body.AddRange(code.GetRange(h, t - h));
        int Region(State s, LoopLoad q) => q.Read(s).Table?.Region ?? -1;
        // Executing a single removal directly also exposes the exact
        // chosen row to callers that check more than the final sum.
        bool Ready(State s) => steps.Read(s).K is not (0 or 1) && WholeArray(values.Read(s)) != null &&
            Region(s, queues[0]) != Region(s, queues[1]) &&
            queues.All(q => s.Mem.TryGetValue(Region(s, q), out var key) && _queues.TryGetValue(key, out var queue) &&
                queue.Model.Keyed && (_loopPrefixSites != null || queue is { Prefix: not null, Entries.IsEmpty: true }));
        var scan = new RemovalScan(values, steps, round, total, selected, edges[0], edges[1]);
        Val Generate(LoopFacts facts) => RemovalFacts(scan, facts, Region(facts.Entry, queues[0]), Region(facts.Entry, queues[1]));
        void Exit(State st)
        {
            var valuesAtExit = values.Read(st).Span!;
            _removals.Add(new(MemoryVersion(st.Mem, valuesAtExit.Mem), valuesAtExit.Length,
                steps.Read(st), scan.LeftSize!, scan.RightSize!, st.Locals[total], st.Path));
        }
        return TrackScan(loop, new(Generate, Applicable: Ready, CollectionDestinations: [.. queues], OnExit: Exit));
    }

    sealed record RemovalScan(LoopLoad Values, LoopLoad Steps, int Round, int Total, int Selected, int Low, int High)
    {
        public Val? LeftSize, RightSize;
        public QueueVersion? Left, Right;
    }

    Val RemovalFacts(RemovalScan scan, LoopFacts facts, int left, int right)
    {
        var head = facts.Head;
        var entry = facts.Entry;
        var array = scan.Values.Read(entry).Span!;
        Val n = array.Length, k = scan.Steps.Read(entry);
        Val Add(Val a, Val b) => _s.Binary("bvadd", a, b);
        Val Sub(Val a, Val b) => _s.Binary("bvsub", a, b);
        Val Wide(Val x) => _s.Resize(x, 64, true);
        Cond Le(Val x, Val y) => _s.Compare("bvule", x, y);
        Cond Lt(Val x, Val y) => _s.Compare("bvult", x, y);
        Cond Eq(Val x, Val y) => _s.Compare("=", x, y);
        void When(Cond test, Cond goal) => facts.Add(_s.Or(_s.Not(test), goal));
        Val Value(Val i) => ElementOf(entry, array, i);
        Val Key(Val i) => PairKey(_s.Name($"(concat {i.Smt} {Value(i).Smt})", 64));
        Val End(State s) => Add(s.Locals[scan.High], OneIndex);
        Val lo = head.Locals[scan.Low], end = End(head);
        Val a = entry.Locals[scan.Low], b = Sub(n, End(entry));
        Val round = head.Locals[scan.Round], sum = head.Locals[scan.Total];
        facts.Add(Le(k, n));
        facts.Add(Le(round, k));
        facts.Add(Le(a, lo));
        facts.Add(Le(lo, end));
        facts.Add(Le(end, n));
        facts.Add(Le(end, End(entry)));
        var gap = Lt(lo, end);

        // At an arbitrary cut the remaining list consists of two sets
        // in original order and an untouched middle. Each set may have
        // holes. A nonempty middle requires both ends to be at capacity.
        QueueVersion Side(int region, bool front)
        {
            if (facts.Assuming)
            {
                string name = $"pending{_queues.Count}";
                var count = _s.Fresh(name + "_count", 32);
                _inferredOrderState.Add(count.Smt);
                var live = QueueIndexMap(name + "_live");
                QueueEntry At(Val i) => new(i, Key(i), _s.And(_s.NonZero(count),
                    _s.And(front ? Lt(i, lo) : Le(end, i), _s.NonZero(live(i)))));
                head.Mem = head.Mem.SetItem(region, QueueState(QueueModel.Priority, [], count,
                    prefix: new(n, count, At)));
            }
            return _queues[head.Mem[region]];
        }
        var x = Side(left, true);
        var y = Side(right, false);
        facts.Add(Le(x.Count, a));
        facts.Add(Le(y.Count, b));
        When(gap, Eq(x.Count, a));
        When(gap, Eq(y.Count, b));
        // The three parts are disjoint and cover the remaining indices.
        // Initial proves coverage. Transition checks one removal, and
        // moves exactly one boundary item iff the middle is nonempty.
        if (facts.Assuming)
            facts.Add(Eq(Add(Add(x.Count, y.Count), Sub(end, lo)), Sub(n, round)));
        var magnitude = _s.Binary("bvshl", Wide(round), Smt.Const(31, 64));
        facts.Add(_s.Compare("bvsle", Sub(Smt.Const(0, 64), magnitude), sum));
        facts.Add(_s.Compare("bvsle", sum, magnitude));

        if (facts.Assuming)
        {
            RequireExactWitness("a priority selection loop");
            _queueLoopName = "priority selection";
            _retryScanPrefix = true;
            (scan.LeftSize, scan.RightSize, scan.Left, scan.Right) = (a, b, x, y);
        }
        else if (facts.BeforeStep == null)
        {
            facts.Add(Eq(round, ZeroIndex));
            facts.Add(Eq(sum, Smt.Const(0, 64)));
            facts.Add(_s.Or(_s.Not(_s.NonZero(k)), _s.NonZero(Add(a, b))));
            void Initial(QueueVersion queue, Val size, bool front)
            {
                var p = queue.Prefix!;
                facts.Add(Eq(queue.Count, size));
                facts.Add(Le(p.Length, n));
                facts.Add(facts.All(ZeroIndex, n, i =>
                {
                    var item = p.At(i);
                    var valid = _s.And(Lt(i, p.Length), item.Live);
                    var expected = front ? Lt(i, lo) : Le(end, i);
                    return _s.And(Eq(_s.FromCond(expected), _s.FromCond(valid)),
                        _s.Or(_s.Not(valid), _s.And(Eq(item.Element, i), Eq(item.Priority, Key(i)))));
                }));
            }
            Initial(x, a, true);
            Initial(y, b, false);
        }
        else
        {
            var before = facts.BeforeStep;
            Val start = before[scan.Low], stop = Add(before[scan.High], OneIndex);
            Val winner = head.Locals[scan.Selected];
            var first = Lt(winner, start);
            var refill = Lt(start, stop);
            facts.Add(Lt(winner, n));
            facts.Add(Eq(round, Add(before[scan.Round], OneIndex)));
            facts.Add(Eq(sum, Add(before[scan.Total], Wide(Value(winner)))));
            // A removal must consume the actual minimum of its side.
            // It must also beat the other head, including the index tie.
            void Transition(QueueVersion old, QueueVersion next, Cond take, Val boundary)
            {
                if (next.Prefix is not { } p || next.Entries.Length > 1)
                    throw new Unsupported("a priority selection with multiple insertions");
                var present = _s.NonZero(old.Count);
                When(take, _s.And(old.Prefix!.At(winner).Live, Eq(winner, old.Position!)));
                When(present, Le(Key(winner), Key(old.Position!)));
                var insert = _s.And(take, refill);
                facts.Add(Eq(next.Count, Add(Sub(old.Count, _s.FromCond(take)), _s.FromCond(insert))));
                var added = next.Entries.FirstOrDefault();
                facts.Add(Eq(_s.FromCond(added?.Live ?? Cond.False), _s.FromCond(insert)));
                if (added != null) When(insert, _s.And(Eq(added.Element, boundary), Eq(added.Priority, Key(boundary))));
                facts.Add(Eq(p.Length, n));
                facts.Add(facts.All(ZeroIndex, n, i =>
                {
                    var prior = old.Prefix!.At(i);
                    var now = p.At(i);
                    var keep = _s.And(prior.Live, _s.Not(Eq(i, winner)));
                    return _s.And(Eq(_s.FromCond(now.Live), _s.FromCond(keep)),
                        _s.Or(_s.Not(keep), _s.And(Eq(now.Element, i), Eq(now.Priority, Key(i)))));
                }));
            }
            Transition(scan.Left!, x, first, start);
            Transition(scan.Right!, y, _s.Not(first), Sub(stop, OneIndex));
            facts.Add(Eq(lo, Add(start, _s.FromCond(_s.And(first, refill)))));
            facts.Add(Eq(end, Sub(stop, _s.FromCond(_s.And(_s.Not(first), refill)))));
        }
        return Sub(Wide(k), Wide(round));
    }
}
