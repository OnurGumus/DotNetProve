using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // Infer a stable partition of the indices of an array or string.
    // The branch suggests a classifier. The actual Enqueue effects must
    // establish the partition, including on the path where a queue is idle.
    Loop? QueuePartition(Frame f, List<Instruction> code, int b)
    {
        var back = code[b];
        int h = code.FindIndex(x => x.Pc == back.Target);
        if (h < 3 || b - h < 12) return null;
        var enter = code[h - 1];
        int t = code.FindIndex(x => x.Pc == enter.Target);
        int range = -1, cursor;
        if (enter.Code is Br or Br_s)
        {
            if (t <= h || t >= b || !code[t].LoadsLocal || back.Code is not (Blt or Blt_s)) return null;
            cursor = code[t].Local;
        }
        else
        {
            // F# for i in 0 .. length - 1 checks for an empty range before
            // entry and compares the incremented index with end + 1.
            if (!f.Method.M.IsFSharp || code[h].Code != Nop || !BlockRules.RangeEntry((int)enter.Code, (int)back.Code, enter.Target, back.End)
                || !code[h - 3].LoadsLocal || !code[h - 2].LoadsLocal ||
                !code[b - 4].LoadsLocal || !code[b - 3].LoadsLocal ||
                IntLiteral(code[b - 2]) != 1 || code[b - 1].Code != Add) return null;
            t = b - 4;
            cursor = code[t].Local;
            range = code[h - 3].Pc;
        }
        if (t - h < 12 || (uint)cursor >= f.LocalSlots.Length || f.LocalSlots[cursor] != ScalarSlot("Int32") ||
            f.LocalRegion[cursor] >= 0 || code.Any(x => (x.Pc < back.Target || x.Pc > back.Pc) &&
                ControlFlow.EntersLoop(x.Target, back.Target, range < 0 ? enter.Target : -1, back.End))) return null;
        var body = code.GetRange(h, t - h);
        body.RemoveAll(x => x.Code == Nop);
        // Source, index, read, optional literal and a comparison.
        // Capturing the input in a contract predicate adds a field load.
        if (body.Count < 13 || ReadLoopLoad(f, body, 0) is not (var source, var type) ||
            (source.Local ? f.LocalRegion : f.ArgRegion)[source.Index] >= 0) return null;
        bool Index(Instruction x) => x.LoadsLocal && x.Local == cursor;
        Callee Resolve(Instruction x) => world.Resolve(f.Method.M, MetadataTokens.EntityHandle(x.Operand));
        bool StringMember(Instruction x, string name)
        {
            if (x.Code != Callvirt) return false;
            var call = Resolve(x);
            if (call.Key != name) return false;
            RequireFrameworkMember(call);
            return true;
        }
        int p = source.Size;
        if (!Index(body[p++])) return null;
        var read = body[p++];
        if (type.Kind == 't')
        {
            if (!StringMember(read, "System.String::get_Chars(Int32)Char")) return null;
        }
        else if (type.Type != "array" || (type.Elem, read.Code) is not
            (("Int32", Ldelem_i4) or ("Boolean", Ldelem_u1) or ("Char", Ldelem_u2))) return null;
        int? literal = IntLiteral(body[p]);
        if (literal != null) p++;
        var test = body[p++];
        if (test.Code is not (>= Brfalse_s and <= Blt_un_s or >= Brfalse and <= Blt_un)) return null;
        string op = BlockRules.BranchTest((int)test.Code);
        if ((op == "") != (literal == null)) return null;

        // Choose a receiver, enqueue the cursor, then increment it.
        if (body.Count - p != 9 || QueueReceiver(f, body, p) is not (var fall, var fallModel) ||
            QueueReceiver(f, body, p + 2) is not (var taken, var model) ||
            model != QueueModel.Fifo || fallModel != model ||
            body[p + 1].Code is not (Br or Br_s) || body[p + 1].Target != body[p + 3].Pc ||
            test.Target != body[p + 2].Pc || !Index(body[p + 3]) || body[p + 4].Code != Callvirt ||
            !Index(body[p + 5]) || IntLiteral(body[p + 6]) != 1 || body[p + 7].Code is not (Add or Add_ovf) ||
            !body[p + 8].StoresLocal || body[p + 8].Local != cursor) return null;
        var enqueue = Resolve(body[p + 4]);
        if (enqueue.Key != model.Methods + model.Insert || enqueue.TypeArgs is not ["Int32"]) return null;
        RequireFrameworkMember(enqueue);
        if (range < 0)
        {
            // Only replay a read-only guard. It still runs in the interpreter.
            if (ReadLoopLoad(f, code, t + 1)?.Load != source) return null;
            int length = t + 1 + source.Size;
            if (type.Kind == 't')
            {
                if (b != length + 1 || !StringMember(code[length], "System.String::get_Length()Int32")) return null;
            }
            else if (b != length + 2 || code[b - 2].Code != Ldlen || code[b - 1].Code != Conv_i4) return null;
        }
        // A range cuts at its first nop. Start its body after the nop so
        // the actual back edge reaches the cut outside the acyclic walk.
        var loop = new Loop(back.Target, range < 0 ? enter : code[h], enter.Target, back.End, range);
        loop.Modified.Add((false, cursor));
        loop.Body.AddRange(code.GetRange(h, (range < 0 ? t : b + 1) - h));

        int Empty(State state, LoopLoad load) =>
            load.Read(state).Table is { Region: var region } && state.Mem.TryGetValue(region, out var version) &&
            _queues.TryGetValue(version, out var queue) && queue.Model == QueueModel.Fifo &&
            queue is { Prefix: null, Count.K: 0, Entries.IsEmpty: true } ? region : -1;
        bool Ready(State state) => state.Locals[cursor].K == 0 && source.Read(state).Span is { } span &&
            Empty(state, taken) is >= 0 and var left && Empty(state, fall) is >= 0 and var right && left != right &&
            // Small bounded callers keep exact execution. A counterexample
            // replay already executes the original loop for a short prefix.
            (_loopPrefixSites != null ||
             Answer(_s.And(state.Path, _s.Compare("bvugt", span.Length, Smt.Const(ExactItems, 32))), limitMs: 100) != "unsat");

        Cond TakesBranch(Val value)
        {
            var v = _s.Resize(value, 32, false);
            Cond result = op == "" ? _s.NonZero(v) : _s.Compare(op, v, Smt.Const(unchecked((uint)literal!.Value), 32));
            return InstructionSemantics.NegatesTest((int)test.Code) ? _s.Not(result) : result;
        }

        Val Generate(LoopFacts facts)
        {
            var measure = PartitionFacts(facts, cursor, source, taken, fall, TakesBranch);
            if (range < 0 ? facts.Assuming : facts.Head.Pc == loop.Exit)
            {
                var scan = new object();
                string Version(LoopLoad q) => facts.Head.Mem[q.Read(facts.Head).Table!.Region];
                var span = source.Read(facts.Entry).Span!;
                var input = new PartitionInput(MemoryVersion(facts.Entry.Mem, span.Mem), span.Start.Smt, span.ElemBytes, op, literal);
                bool positive = !InstructionSemantics.NegatesTest((int)test.Code);
                var snapshot = new State { Mem = facts.Entry.Mem, Path = Cond.True, Stack = [] };
                Cond Label(Val k)
                {
                    var takenHere = TakesBranch(ElementOf(snapshot, span, k));
                    return positive ? takenHere : _s.Not(takenHere);
                }
                _partitionVersions.Add(Version(taken), new(scan, positive, Cond.True, input, span, Label));
                _partitionVersions.Add(Version(fall), new(scan, !positive, Cond.True, input, span, Label));
            }
            return measure;
        }
        return TrackScan(loop, new(Generate, Applicable: Ready, CollectionDestinations: [taken, fall], CheckRangeExit: true));
    }

    // Only unmodified versions of the same scan form a partition.
    // F# can join the scan with an empty range. Both sides must then
    // select their prefixes under the very same condition.
    sealed record PartitionInput(string Memory, string Offset, int Bytes, string Comparison, int? Literal);
    sealed record PartitionSide(object Scan, bool Positive, Cond Present, PartitionInput Input, SpanV Source, Func<Val, Cond> Label);
    readonly Dictionary<string, PartitionSide> _partitionVersions = new();

    bool SamePartition(string a, string b) =>
        _partitionVersions.TryGetValue(a, out var x) && _partitionVersions.TryGetValue(b, out var y) &&
        x.Scan == y.Scan && x.Positive != y.Positive && x.Present == y.Present;

    Val PartitionFacts(LoopFacts facts, int cursor, LoopLoad input, LoopLoad taken, LoopLoad fall, Func<Val, Cond> choose)
    {
        var source = input.Read(facts.Entry).Span!;
        var head = facts.Head;
        var i = head.Locals[cursor];
        var remaining = CounterFacts(facts, i, source.Length, -1);
        Cond Left(Val k) => choose(facts.At(facts.Entry, source, k));
        int Region(LoopLoad q) => q.Read(head).Table!.Region;
        QueueVersion Read(LoopLoad q) => _queues[head.Mem[Region(q)]];

        if (facts.Assuming)
        {
            RequireExactWitness("queue partition");
            _queueLoopName = "queue partition";
            _retryScanPrefix = true;
            string name = $"partition{_queues.Count}";
            var count = _s.Fresh(name + "_count", 32);
            _inferredOrderState.Add(count.Smt);
            _sampleQueueCounts.Add(count.Smt);
            var slot = QueueIndexMap(name + "_slot");
            void Install(LoopLoad q, Val size, string suffix, bool left)
            {
                var origin = QueueIndexMap(name + suffix);
                QueueEntry At(Val k) => new(origin(k), ZeroIndex, Cond.True);
                var prefix = new QueuePrefix(size, size, At);
                head.Mem = head.Mem.SetItem(Region(q), QueueState(QueueModel.Fifo, [], size, prefix: prefix));
                // The first input is also the head of the queue it selects.
                Cond first = Left(ZeroIndex);
                var startsHere = _s.And(_s.NonZero(i), left ? first : _s.Not(first));
                facts.Add(_s.Or(_s.Not(startsHere),
                    _s.And(_s.NonZero(size), _s.Compare("=", origin(ZeroIndex), ZeroIndex))));
                _s.NoteAccess(origin(ZeroIndex).Smt);
                facts.Add(facts.All(ZeroIndex, size, k =>
                {
                    var pos = origin(k);
                    var order = _s.Or(_s.Not(_s.NonZero(k)),
                        _s.Compare("bvult", origin(_s.Binary("bvsub", k, OneIndex)), pos));
                    var route = Left(pos);
                    return _s.And(_s.And(order, _s.Compare("bvult", pos, i)),
                        _s.And(left ? route : _s.Not(route), _s.Compare("=", slot(pos), k)));
                }));
            }
            facts.Add(_s.Compare("bvule", count, i));
            Install(taken, count, "_left", true);
            Install(fall, _s.Binary("bvsub", i, count), "_right", false);
            facts.Add(facts.All(ZeroIndex, i, pos =>
            {
                Cond Contains(QueueVersion queue) => _s.And(_s.Compare("bvult", slot(pos), queue.Count),
                    _s.Compare("=", queue.Prefix!.At(slot(pos)).Element, pos));
                var route = Left(pos);
                return _s.Or(_s.And(route, Contains(Read(taken))), _s.And(_s.Not(route), Contains(Read(fall))));
            }));
        }
        else if (facts.BeforeStep is { } before)
        {
            // The old two prefixes are immutable. Appending i to its
            // designated queue extends the inverse by slot(i) = old count.
            // Every old origin is strictly below i, so the insertion is
            // ordered, unique and leaves the old inverse unchanged.
            Val k = before[cursor];
            facts.Add(_s.Compare("=", i, _s.Binary("bvadd", k, OneIndex)));
            void CheckAppend(QueueVersion queue, Cond route)
            {
                if (queue.Prefix is not { } old || queue.Entries.Length > 1)
                    throw new Unsupported("a partition step with an unexpected queue update");
                facts.Add(_s.Compare("=", old.Length, old.Count));
                facts.Add(_s.Compare("=", queue.Count, _s.Binary("bvadd", old.Count, _s.FromCond(route))));
                if (queue.Entries is [var added])
                {
                    facts.Add(_s.Compare("=", _s.FromCond(added.Live), _s.FromCond(route)));
                    facts.Add(_s.Or(_s.Not(added.Live), _s.Compare("=", added.Element, k)));
                }
                else facts.Add(_s.Not(route));
            }
            var goesLeft = Left(k);
            CheckAppend(Read(taken), goesLeft);
            CheckAppend(Read(fall), _s.Not(goesLeft));
        }
        facts.Add(_s.Compare("bvule", Read(taken).Count, i));
        facts.Add(_s.Compare("=", Read(fall).Count, _s.Binary("bvsub", i, Read(taken).Count)));
        return remaining;
    }
}
