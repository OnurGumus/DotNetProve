using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // The entry at k is the value inserted at iteration k.
    // Keep the source memory from loop entry, even if the caller later
    // overwrites an input array. FIFO and LIFO take a contiguous part of
    // this history. Priority order needs a live bit per insertion.
    // Removed records which old slot a new entry may take on this step.
    sealed record QueuePrefix(Val Length, Val Count, Func<Val, QueueEntry> At, Val? Removed = null);

    Func<Val, Val> QueueIndexMap(string symbol)
    {
        _s.Defs.Append($"(declare-fun {symbol} ((_ BitVec 32)) (_ BitVec 32))\n");
        _inferredOrderState.Add(symbol);
        return k => _s.Name($"({symbol} {k.Smt})", 32);
    }

    string? _queueLoopName;

    (LoopLoad Load, QueueModel Model)? QueueReceiver(Frame f, List<Instruction> code, int at)
    {
        if (ReadLoopLoad(f, code, at) is not ({ Field: null } load, var slot) ||
            (load.Local ? f.LocalRegion : f.ArgRegion)[load.Index] >= 0 ||
            QueueModel.ForType(slot.Type) is not { } model) return null;
        return (load, model);
    }

    Loop? QueueFill(Frame f, List<Instruction> code, int b)
    {
        if (b < 4) return null;
        int h = code.FindIndex(x => x.Pc == code[b].Target);
        if (h < 3 || code[h - 1].Code is not (Br or Br_s)) return null;
        int t = code.FindIndex(x => x.Pc == code[h - 1].Target);
        if (t - h < 8 || t + 1 >= b || QueueReceiver(f, code, h) is not (var queue, var model) ||
            ReadLoopLoad(f, code, t + 1) is not (var source, var bound)) return null;
        bool byLength = bound.Type == "array" && t + 3 + source.Size == b &&
            code[b - 2].Code == Ldlen && code[b - 1].Code == Conv_i4;
        if (!byLength && (!model.Keyed || bound != ScalarSlot("Int32") || t + 1 + source.Size != b)) return null;
        bool range = model.Keyed && (!byLength || IntLiteral(code[h - 3]) != 0);
        if (!CountedLoop(f, code, h - 1, code[b], out int countdown, range ? null : 0) || countdown >= 0) return null;
        int cursor = code[t].Local;
        bool Addressed(LoopLoad load) => (load.Local ? f.LocalRegion : f.ArgRegion)[load.Index] >= 0;
        if (Addressed(source) || f.LocalRegion[cursor] >= 0 || source.Local && source.Index == cursor) return null;
        int enqueue = code.FindIndex(h + 1, t - h - 4, x => x.Code == Callvirt);
        if (enqueue < 0) return null;
        var call = world.Resolve(f.Method.M, MetadataTokens.EntityHandle(code[enqueue].Operand));
        if (call.Key != model.Methods + model.Insert || call.TypeArgs.Length != (model.Keyed ? 2 : 1)) return null;
        RequireFrameworkMember(call);

        // Read the element and optional priority independently. Check
        // the candidate against the actual call at the back edge.
        int p = h + 1;
        List<LoopLoad> arrays = byLength ? [source] : [];
        Func<State, Val, Val>? Operand(string type)
        {
            if (p >= enqueue) return null;
            if (IntLiteral(code[p]) is int literal && type is "Int32" or "UInt32")
            {
                p++;
                return (_, _) => Smt.Const(unchecked((uint)literal), 32);
            }
            if (ReadLoopLoad(f, code, p) is not var (load, slot) || Addressed(load)) return null;
            p += load.Size;
            if (slot.Type == "array" && slot.Elem == type && p + 1 < enqueue &&
                code[p].LoadsLocal && code[p].Local == cursor && code[p + 1].Code is Ldelem_i4 or Ldelem_u4 or Ldelem_i8)
            {
                p += 2;
                arrays.Add(load);
                return (state, k) => ElementOf(state, load.Read(state).Span!, k);
            }
            if (!QueueModel.Integer(type) || slot != ScalarSlot(type)) return null;
            if (load.Local && load.Index == cursor) return (_, k) => k;
            return (state, _) => load.Read(state);
        }
        var values = ReadLoopLoad(f, code, p)?.Load;
        var item = Operand(call.TypeArgs[0]);
        Func<State, Val, Val>? Priority()
        {
            if (!model.Keyed) return null;
            if (call.TypeArgs[1] != PairPriority) return Operand(call.TypeArgs[1]);
            var first = Operand("Int32");
            var second = Operand("Int32");
            if (first == null || second == null || p >= enqueue || code[p].Code != Newobj) return null;
            var ctor = world.Resolve(f.Method.M, MetadataTokens.EntityHandle(code[p++].Operand));
            if (ctor.Key != "System.ValueTuple`2::.ctor(!0,!1)Void" || ctor.TypeArgs is not ["Int32", "Int32"]) return null;
            RequireFrameworkMember(ctor);
            return (state, k) => PairKey(_s.Name($"(concat {second(state, k).Smt} {first(state, k).Smt})", 64));
        }
        var priority = Priority();
        if (item == null || model.Keyed && priority == null || p != enqueue) return null;
        QueueEviction? eviction = null;
        if (enqueue != t - 5)
        {
            if (range) return null;
            eviction = ReadQueueEviction(model, f, code, h, enqueue, t, b, queue, cursor);
            if (eviction == null) return null;
            if (eviction.Total >= 0 && (call.TypeArgs is not ["Int32", "Int32"] ||
                values != source || arrays.Count != 3 || arrays[1] != source || arrays[2] != source)) return null;
        }
        // The only internal branches are the recognized eviction and
        // score guards and the joins emitted for them by F#.
        var loop = new Loop(code[h].Pc, code[h - 1], code[t].Pc, code[b].End, -1);
        if (code.Any(x => x.Code.IsBranch() && x != code[b] && x.Pc != eviction?.Skip && x.Pc != eviction?.Join &&
            x.Pc != eviction?.Record?.Skip && x.Pc != eviction?.Record?.Join &&
            ControlFlow.EntersLoop(x.Target, loop.Header, loop.Test, loop.Exit))) return null;

        bool Applicable(State state) =>
            (range || state.Locals[cursor].K == 0) && arrays.All(a => WholeArray(a.Read(state)) != null) &&
            (eviction?.Record is not { } score || WholeArray(score.Factors.Read(state)) != null) &&
            queue.Read(state).Table is { Region: var region } &&
            state.Mem.TryGetValue(region, out string? name) && _queues.TryGetValue(name, out var initial) &&
            initial.Model == model && initial is { Prefix: null, Count.K: 0 } && initial.Entries.IsEmpty &&
            (eviction is not { Total: >= 0 } || !ShortPriorityInput(state, source.Read(state).Span!));

        RetainedQueue? retained = null;
        Val Generate(LoopFacts facts)
        {
            State head = facts.Head;
            Val i = head.Locals[cursor], limit = source.Read(head);
            if (byLength) limit = limit.Span!.Length;
            Val start = facts.Entry.Locals[cursor];
            Val remaining;
            if (range)
            {
                // Keep original array positions as identities. Positions
                // before start were never enqueued, even if their keys tie.
                var end = _s.Ite(_s.Compare("bvslt", limit, start), start, limit);
                facts.Add(_s.Compare("bvsge", start, ZeroIndex));
                facts.Add(_s.And(_s.Compare("bvsle", start, i), _s.Compare("bvsle", i, end)));
                remaining = _s.Binary("bvsub", _s.Resize(end, 64, true), _s.Resize(i, 64, true));
            }
            else remaining = CounterFacts(facts, i, limit, countdown);
            int region = queue.Read(head).Table!.Region;
            QueueEntry At(Val k) => new(item(facts.Entry, k), priority?.Invoke(facts.Entry, k) ?? ZeroIndex,
                range ? _s.Compare("bvule", start, k) : Cond.True);
            Val count = range ? _s.Binary("bvsub", i, start) : i;
            if (eviction != null)
            {
                Val bound = eviction.Limit(facts.Entry);
                Val capacity = _s.Ite(_s.Compare("bvslt", bound, ZeroIndex), ZeroIndex, bound);
                count = _s.Ite(_s.Compare("bvult", i, capacity), i, capacity);
            }
            if (facts.Assuming)
            {
                // The empty queue establishes the base case. At an arbitrary
                // header represent all earlier enqueues, in insertion order.
                RequireExactWitness(model.Name + " loop");
                _queueLoopName = model.Name;
                _retryScanPrefix = true;
                var prefix = new QueuePrefix(i, count, At);
                if (model.Keyed && eviction != null)
                {
                    retained = RetainEntries(facts, i, count, At, PrioritySlot(call.TypeArgs[1]));
                    prefix = retained.Prefix;
                }
                head.Mem = head.Mem.SetItem(region, QueueState(model, [], count, prefix: prefix));
            }
            else
            {
                var current = _queues[head.Mem[region]];
                facts.Add(_s.Compare("=", current.Count, count));
                if (facts.BeforeStep is { } before)
                {
                    // Check the appended pair, any eviction and the cursor advance.
                    if (current.Prefix == null || current.Entries is not [var added])
                        throw new Unsupported("a collection loop without a single insertion");
                    Val k = before[cursor];
                    var expected = At(k);
                    facts.Add(_s.Compare("=", current.Prefix.Length, k));
                    facts.Add(_s.Compare("=", i, _s.Binary("bvadd", k, OneIndex)));
                    if (!model.Keyed) CheckOrderedRange(facts, model, current.Prefix, added, count);
                    else if (eviction == null) facts.Add(added.Live);
                    else CheckRetention(facts, retained!, current.Prefix, added, i, count);
                    facts.Add(_s.Compare("=", added.Element, expected.Element));
                    facts.Add(_s.Compare("=", added.Priority, expected.Priority));
                }
            }
            if (eviction is { Total: >= 0 } total)
                CheckRetainedTotal(facts, total, source, i, retained, _queues[head.Mem[region]]);
            return remaining;
        }
        loop.Modified.Add((false, cursor));
        if (eviction is { Temporary: >= 0 }) loop.Modified.Add((false, eviction.Temporary));
        if (eviction is { Total: >= 0 }) loop.Modified.Add((false, eviction.Total));
        if (eviction?.Record is { } record) loop.Modified.Add((false, record.Best));
        loop.Body.AddRange(code.GetRange(h, t - h));
        return TrackScan(loop, new(Generate, Applicable: Applicable, CollectionDestinations: [queue]));
    }

    sealed record QueueEviction(Func<State, Val> Limit, int Skip, int Join, int Temporary, int Total, PriorityRecord? Record);
    sealed record PriorityRecord(int Best, LoopLoad Factors, string Operation, int Skip, int Join);

    QueueEviction? ReadQueueEviction(QueueModel model, Frame f, List<Instruction> code, int h, int enqueue, int t, int b, LoopLoad queue, int cursor)
    {
        bool Receiver(int at) => ReadLoopLoad(f, code, at)?.Load == queue;
        bool Member(int at, string name)
        {
            if (code[at].Code != Callvirt) return false;
            var call = world.Resolve(f.Method.M, MetadataTokens.EntityHandle(code[at].Operand));
            if (call.Key != model.Methods + name) return false;
            RequireFrameworkMember(call);
            return true;
        }
        int p = enqueue + 1;
        int total = -1;
        // A running total can consume the removal. Only identify the
        // accumulator and its write set here. Check both updates in IL.
        if (model.Keyed && p + 7 <= t - 4 && code[p].LoadsLocal &&
            f.LocalSlots[code[p].Local] == ScalarSlot("Int64") && f.LocalRegion[code[p].Local] < 0)
        {
            total = code[p++].Local;
            if (ReadLoopLoad(f, code, p) is not (var load, { Type: "array", Elem: "Int32" })) return null;
            p += load.Size;
            if (p + 5 > t - 4 || !code[p].LoadsLocal || code[p].Local != cursor ||
                code[p + 1].Code != Ldelem_i4 || code[p + 2].Code != Conv_i8 ||
                code[p + 3].Code is not (Add or Add_ovf or Sub or Sub_ovf) ||
                !code[p + 4].StoresLocal || code[p + 4].Local != total) return null;
            p += 5;
        }
        Func<State, Val> limit;
        if (p + 7 > t - 4 || !Receiver(p) || !Member(p + 1, "get_Count()Int32")) return null;
        p += 2;
        if (IntLiteral(code[p]) is int n)
        {
            limit = _ => Smt.Const(unchecked((uint)n), 32);
            p++;
        }
        else if (ReadLoopLoad(f, code, p) is (var bound, var type) && type == ScalarSlot("Int32") &&
            (bound.Local ? f.LocalRegion : f.ArgRegion)[bound.Index] < 0 && !(bound.Local && bound.Index == cursor))
        {
            limit = bound.Read;
            p += bound.Size;
        }
        else return null;
        if (p + 4 > t - 4 || code[p].Code is not (Ble or Ble_s)) return null;
        int skip = code[p].Pc, temp = -1;
        int target = code[p++].Target;
        bool save = total >= 0 && Receiver(p);
        if (total >= 0 && !save)
        {
            if (p + 5 > t - 4 || !code[p].LoadsLocal || code[p].Local != total) return null;
            ++p;
        }
        if (!Receiver(p) || !Member(p + 1, model.Remove)) return null;
        p += 2;
        if (total >= 0)
        {
            if (save)
            {
                // F# can bind the evicted value before loading the sum.
                if (p + 6 > t - 4 || !code[p].StoresLocal || !code[p + 1].LoadsLocal ||
                    code[p + 1].Local != total || !code[p + 2].LoadsLocal || code[p + 2].Local != code[p].Local)
                    return null;
                temp = code[p].Local;
                if (f.LocalRegion[temp] >= 0 || code.GetRange(h, b - h).Count(x => x.Local == temp) != 2) return null;
                p += 3;
            }
            if (code[p].Code == ILOpCode.Call)
            {
                if (!ArithmeticHelper(code[p++], false, out _)) return null;
            }
            else
            {
                if (p + 3 > t - 4 || code[p].Code != Conv_i8 ||
                    code[p + 1].Code is not (Sub or Sub_ovf or Add or Add_ovf)) return null;
                p += 2;
            }
            if (!code[p].StoresLocal || code[p++].Local != total) return null;
        }
        else
        {
            // F# may save the ignored removal. No guard or body may read it.
            var discard = code[p++];
            if (discard.Code != Pop)
            {
                if (!discard.StoresLocal || f.LocalRegion[discard.Local] >= 0 ||
                    code.GetRange(h, b - h).Count(x => x.Local == discard.Local) != 1) return null;
                temp = discard.Local;
            }
        }
        bool Join(int targetPc, out int jump)
        {
            jump = -1;
            if (p + 3 <= t - 4 && code[p].Code == Nop && code[p + 1].Code is Br or Br_s &&
                code[p + 1].Target == code[p + 3].Pc && code[p + 2].Code == Nop)
            {
                jump = code[p + 1].Pc;
                p += 3;
                return targetPc == code[p - 1].Pc;
            }
            return targetPc == code[p].Pc;
        }
        if (!Join(target, out int join)) return null;
        PriorityRecord? record = null;
        if (p != t - 4)
        {
            // Optional reduction of full prefixes. The helper suggests a
            // score expression. Its outputs still have to prove the maximum
            // recurrence on every path, including the first full prefix.
            if (total < 0 || p + 11 > t - 4 || !Receiver(p) || !Member(p + 1, "get_Count()Int32") ||
                !code[p + 2].LoadsLocal && code[p + 2].Argument < 0 && IntLiteral(code[p + 2]) == null ||
                code[p + 3].Code is not (Bne_un or Bne_un_s) || !code[p + 4].LoadsLocal ||
                !code[p + 5].LoadsLocal || code[p + 5].Local != total ||
                ReadLoopLoad(f, code, p + 6) is not (var factors, { Type: "array", Elem: "Int32" })) return null;
            int best = code[p + 4].Local;
            var branch = code[p + 3];
            p += 6 + factors.Size;
            if (best == total || f.LocalRegion[best] >= 0 || f.LocalSlots[best] != ScalarSlot("Int64") ||
                p + 4 > t - 4 || !code[p].LoadsLocal || code[p].Local != cursor ||
                code[p + 1].Code != Ldelem_i4 || code[p + 2].Code != ILOpCode.Call ||
                !ArithmeticHelper(code[p + 2], true, out var op) || !code[p + 3].StoresLocal ||
                code[p + 3].Local != best) return null;
            p += 4;
            if (!Join(branch.Target, out int end) || p != t - 4) return null;
            record = new(best, factors, op, branch.Pc, end);
        }
        return new(limit, skip, join, temp, total, record);

        bool ArithmeticHelper(Instruction instruction, bool reduce, out string op)
        {
            op = "";
            var call = world.Resolve(f.Method.M, MetadataTokens.EntityHandle(instruction.Operand));
            if (call.HasThis || call.Sig.ReturnType != "Int64" || call.Def is not { } fn ||
                (reduce ? call.Sig.ParameterTypes is not ["Int64", "Int64", "Int32"] :
                    call.Sig.ParameterTypes is not ["Int64", "Int32"])) return false;
            var method = fn.M.R.GetMethodDefinition(fn.H);
            if (method.RelativeVirtualAddress == 0) return false;
            var body = fn.M.Pe.GetMethodBody(method.RelativeVirtualAddress);
            if (body.ExceptionRegions.Length != 0 ||
                Instructions(new Frame { Method = fn, Il = body.GetILReader() }, false) is not { Count: > 0 } code) return false;
            foreach (var x in code)
            {
                if (x.Argument >= 0 || x.LoadsLocal || x.StoresLocal || IntLiteral(x) != null ||
                    x.Code is Conv_i8 or Ret or Nop || x.Code.IsBranch() && x.Target > x.Pc) continue;
                if (x.Code == ILOpCode.Call && world.Resolve(fn.M, MetadataTokens.EntityHandle(x.Operand)).Key == "System.Math::Max(Int64,Int64)Int64")
                {
                    RequireFrameworkMember(world.Resolve(fn.M, MetadataTokens.EntityHandle(x.Operand)));
                    continue;
                }
                op = x.Code switch
                {
                    Mul or Mul_ovf => "bvmul", Add or Add_ovf => "bvadd", Sub or Sub_ovf => "bvsub", _ => ""
                };
                if (op == "") return false;
            }
            return !reduce || op != "";
        }
    }

    void CheckOrderedRange(LoopFacts facts, QueueModel model, QueuePrefix old, QueueEntry added, Val count)
    {
        // The actual removal has already shortened the old range or
        // consumed the new entry. Check the boundary before folding the
        // surviving tail into the next header's contiguous input range.
        facts.Add(_s.Compare("=", count, _s.Binary("bvadd", old.Count, _s.FromCond(added.Live))));
        if (model == QueueModel.Fifo)
        {
            // A nonempty suffix must end at the newly appended element.
            facts.Add(_s.Or(_s.Not(_s.NonZero(count)), added.Live));
        }
        else
        {
            // A prefix can grow only if it previously contained all inputs.
            facts.Add(_s.Or(_s.Not(added.Live), _s.Compare("=", old.Count, old.Length)));
        }
    }
}
