using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // A pair of FIFO queues can be reduced in any order. Propose the
    // combined count as a measure and check the compiled guard and body.
    Loop? QueueReduction(Frame f, List<Instruction> code, int b)
    {
        var back = code[b];
        int h = code.FindIndex(x => x.Pc == back.Target);
        if (h < 1 || code[h - 1].Code is not (Br or Br_s) || f.LocalRegion.Any(r => r >= 0) ||
            f.ArgRegion.Any(r => r >= 0)) return null;
        int t = code.FindIndex(x => x.Pc == code[h - 1].Target);
        if (t <= h || t >= b || !code.GetRange(t, b - t).Any(x => x.Code == Callvirt) ||
            code.Any(x => (x.Pc < back.Target || x.Pc > back.Pc) &&
                ControlFlow.EntersLoop(x.Target, back.Target, code[t].Pc, back.End))) return null;
        var loop = new Loop(back.Target, code[h - 1], code[t].Pc, back.End, -1);
        var queues = new HashSet<LoopLoad>();
        int removes = 0, inserts = 0;
        bool usesLength = false, readsPending = false;
        for (int j = h; j <= b; j++)
        {
            var x = code[j];
            bool body = j < t;
            if (x.Code.IsBranch())
            {
                if (j != b && (x.Target <= x.Pc || x.Target > (body ? loop.Test : loop.Exit))) return null;
                continue;
            }
            if (x.Code is Nop or Cgt or Clt or Ceq || IntLiteral(x) != null) continue;
            if (x.LoadsLocal || x.Argument >= 0)
            {
                if (QueueReceiver(f, code, j) is (var q, var model) && model == QueueModel.Fifo)
                    queues.Add(q);
                continue;
            }
            if (body && x.StoresLocal)
            {
                loop.Modified.Add((false, x.Local));
                continue;
            }
            // Contract predicates can capture the same input whose
            // length supplies the period. Only read a known closure field.
            if (body && x.Code == Ldfld && ReadLoopLoad(f, code, j - 1) is ({ Field: not null }, var field) &&
                (field.Kind == 't' || field.Type == "array")) continue;
            if (body && x.Code == Ldlen) usesLength = true;
            if (body && x.Code is Add or Sub or Add_ovf or Sub_ovf or Ldlen or Conv_i4) continue;
            if (x.Code is not (Call or Callvirt)) return null;
            var call = world.Resolve(f.Method.M, MetadataTokens.EntityHandle(x.Operand));
            if (body && x.Code == Call && !call.HasThis && call.Sig.ReturnType is "Boolean" or "Int32" &&
                call.Sig.ParameterTypes.All(s => s == "Int32") && DirectHelper(call) && !WritesMemory(call.RequireDefinition())) continue;
            if (body && call.Key == "System.String::get_Length()Int32")
            {
                RequireFrameworkMember(call);
                usesLength = true;
                continue;
            }
            var fifo = QueueModel.Fifo;
            if (call.TypeArgs is not ["Int32"] || call.Key != fifo.Methods + "get_Count()Int32" &&
                (!body || call.Key != fifo.Methods + fifo.Remove && call.Key != fifo.Methods + fifo.Insert)) return null;
            RequireFrameworkMember(call);
            if (body && call.Key == fifo.Methods + "get_Count()Int32") readsPending = true;
            if (call.Key == fifo.Methods + fifo.Remove) removes++;
            if (call.Key == fifo.Methods + fifo.Insert) inserts++;
        }
        if (removes == 0 || queues.Count != 2 || !WritesOnlyInt32Locals(f, loop)) return null;
        loop.Body.AddRange(code.GetRange(h, t - h));
        var inputs = queues.ToArray();
        int Region(State st, LoopLoad q) => q.Read(st).Table?.Region ?? -1;
        bool Ready(State st) => Region(st, inputs[0]) != Region(st, inputs[1]) &&
            inputs.All(q => st.Mem.TryGetValue(Region(st, q), out var key) &&
                _queues.TryGetValue(key, out var queue) && queue.Model == QueueModel.Fifo &&
                (_loopPrefixSites != null || queue.Prefix != null));
        Action<State>? finish = null;
        Val Generate(LoopFacts facts)
        {
            int a = Region(facts.Entry, inputs[0]), b = Region(facts.Entry, inputs[1]);
            var measure = ReductionFacts(facts, a, b, f.NoOverflow);
            // The same cut can be reached with different incoming versions.
            if (facts.Assuming) finish = null;
            string left = facts.Entry.Mem[a], right = facts.Entry.Mem[b];
            if (usesLength && removes == 2 && inserts is 1 or 2 && !_skipQueueOrder && SamePartition(left, right))
            {
                OrderedReduction(facts, a, b, readsPending);
                if (facts.Assuming)
                    finish = ScheduleExit(facts.Entry, a, b, _partitionVersions[left], f.Method, loop.Test);
            }
            return measure;
        }
        return TrackScan(loop, new(Generate, Applicable: Ready, CollectionDestinations: inputs, OnExit: st => finish?.Invoke(st)));
    }

    Val ReductionFacts(LoopFacts facts, int a, int b, bool checkGrowth)
    {
        var head = facts.Head;
        QueueVersion Read(State state, int region) => _queues[state.Mem[region]];
        Val Total(State state) => _s.Binary("bvadd", _s.Resize(Read(state, a).Count, 64, false),
            _s.Resize(Read(state, b).Count, 64, false));
        var initial = Total(facts.Entry);
        // Reserve 2^15 of Int32 headroom per pending item. A strictly
        // smaller total relaxes this bound on every retained element.
        const int growthBits = 15;
        Val Available(Val n) => _s.Binary("bvsub", Smt.Const(1UL << 31, 64),
            _s.Binary("bvshl", n, Smt.Const(growthBits, 64)));
        Cond Fits(Val value, Val limit) => _s.Compare("bvult", _s.Resize(value, 64, false), limit);
        if (facts.Assuming)
        {
            RequireExactWitness("queue reduction");
            _queueLoopName = "queue reduction";
            _retryScanPrefix = true;
            Val Size(int region)
            {
                var count = _s.Fresh($"reduce{_queues.Count}_size{region}", 32);
                _inferredOrderState.Add(count.Smt);
                _sampleQueueCounts.Add(count.Smt);
                return count;
            }
            var left = Size(a);
            var right = Size(b);
            var limit = Available(_s.Binary("bvadd", _s.Resize(left, 64, false), _s.Resize(right, 64, false)));
            void Forget(int region, Val count)
            {
                var item = QueueIndexMap($"reduce{_queues.Count}_item");
                QueueEntry At(Val k)
                {
                    // This parameterization represents every sequence in
                    // range. Its fallback zero fits whenever the queue is live.
                    Val v = item(k);
                    return new(checkGrowth ? _s.Ite(Fits(v, limit), v, ZeroIndex) : v, ZeroIndex, Cond.True);
                }
                var prefix = new QueuePrefix(count, count, At);
                head.Mem = head.Mem.SetItem(region, QueueState(QueueModel.Fifo, [], count, prefix: prefix));
            }
            Forget(a, left);
            Forget(b, right);
        }
        var total = Total(head);
        facts.Add(_s.Compare("bvule", Read(head, a).Count, Read(facts.Entry, a).Count));
        facts.Add(_s.Compare("bvule", Read(head, b).Count, Read(facts.Entry, b).Count));
        facts.Add(_s.Or(_s.Not(_s.NonZero(initial)), _s.NonZero(total)));
        if (checkGrowth)
        {
            facts.Add(_s.Compare("bvult", total, Smt.Const(1UL << (31 - growthBits), 64)));
            var limit = Available(total);
            void Check(QueueVersion queue)
            {
                // A step can only remove from the prefix. ProveLoop checks
                // strict decrease on every back edge, so only the appended
                // items need a new bound. Check the entire prefix on entry.
                if (!facts.Assuming && facts.BeforeStep == null && queue.Prefix is { } p)
                    facts.Add(facts.All(_s.Binary("bvsub", p.Length, p.Count), p.Length, k => Fits(p.At(k).Element, limit)));
                foreach (var entry in queue.Entries)
                    facts.Add(_s.Or(_s.Not(entry.Live), Fits(entry.Element, limit)));
            }
            Check(Read(head, a));
            Check(Read(head, b));
        }
        return total;
    }
}
