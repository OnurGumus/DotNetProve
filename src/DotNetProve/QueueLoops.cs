using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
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

    Dictionary<int, Loop>? QueueLoop(Frame f)
    {
        if (Bound != null || !f.LocalSlots.Any(x => QueueModel.ForType(x.Type) != null)
            || Instructions(f, false) is not { } code) return null;
        int b = code.FindIndex(x => x.Target >= 0 && x.Target < x.Pc);
        if (b < 4) return null;
        int h = code.FindIndex(x => x.Pc == code[b].Target);
        if (h < 3 || code[h - 1].Code is not (Br or Br_s)) return null;
        int t = code.FindIndex(x => x.Pc == code[h - 1].Target);
        if (t - h < 8 || b - t is not (4 or 5) || code[b - 2].Code != Ldlen || code[b - 1].Code != Conv_i4 ||
            !CountedLoop(f, code, h - 1, code[b], out int countdown) || countdown >= 0 ||
            ReadLoopLoad(f, code, t + 1) is not (var source, { Type: "array" }) || t + 3 + source.Size != b ||
            !code[h].LoadsLocal) return null;
        int cursor = code[t].Local, queue = code[h].Local;
        bool Addressed(LoopLoad load) => (load.Local ? f.LocalRegion : f.ArgRegion)[load.Index] >= 0;
        if (Addressed(source) || f.LocalRegion[cursor] >= 0 || f.LocalRegion[queue] >= 0 ||
            QueueModel.ForType(f.LocalSlots[queue].Type) is not { } model) return null;
        int enqueue = code.FindIndex(h + 1, t - h - 4, x => x.Code == Callvirt);
        if (enqueue < 0) return null;
        var call = world.Resolve(f.Method.M, MetadataTokens.EntityHandle(code[enqueue].Operand));
        if (call.Key != model.Methods + model.Insert || call.TypeArgs.Length != (model.Keyed ? 2 : 1)) return null;
        RequireFrameworkMember(call);

        // Read the element and optional priority independently. Check
        // the candidate against the actual call at the back edge.
        int p = h + 1;
        List<LoopLoad> arrays = [source];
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
        var item = Operand(call.TypeArgs[0]);
        var priority = model.Keyed ? Operand(call.TypeArgs[1]) : null;
        if (item == null || model.Keyed && priority == null || p != enqueue) return null;
        QueueEviction? eviction = null;
        if (enqueue != t - 5)
        {
            eviction = ReadQueueEviction(model, f, code, h, enqueue, t, b, queue, cursor);
            if (eviction == null) return null;
        }
        int next = code.FindIndex(b + 1, x => x.Target >= 0 && x.Target < x.Pc);
        Loop? drain = next < 0 ? null : QueueDrain(f, code, b, next, model);
        if (next >= 0 && drain == null) return null;
        // Only the branch around a removal and the F# join for the
        // ignored result may enter the middle of the body.
        var loop = new Loop(code[h].Pc, code[h - 1], code[t].Pc, code[b].End, -1);
        if (code.Any(x => x.Code.IsBranch() && x != code[b] && (next < 0 || x != code[next]) && x.Pc != eviction?.Skip && x.Pc != eviction?.Join &&
            (x.Target <= x.Pc || ControlFlow.EntersLoop(x.Target, loop.Header, loop.Test, loop.Exit)))) return null;

        bool Applicable(State state) =>
            state.Locals[cursor].K == 0 && arrays.All(a => WholeArray(a.Read(state)) != null) &&
            state.Locals[queue].Table is { Region: var region } &&
            state.Mem.TryGetValue(region, out string? name) && _queues.TryGetValue(name, out var initial) &&
            initial.Model == model && initial is { Prefix: null, Count.K: 0 } && initial.Entries.IsEmpty;

        RetainedQueue? retained = null;
        Val Generate(LoopFacts facts)
        {
            State head = facts.Head;
            Val i = head.Locals[cursor], length = source.Read(head).Span!.Length;
            Val remaining = CounterFacts(facts, i, length, countdown);
            int region = head.Locals[queue].Table!.Region;
            QueueEntry At(Val k) => new(item(facts.Entry, k), priority?.Invoke(facts.Entry, k) ?? ZeroIndex, Cond.True);
            Val count = i;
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
                var prefix = new QueuePrefix(i, count, At);
                if (model.Keyed && eviction != null)
                {
                    retained = RetainEntries(facts, i, count, At, SlotOf(call.TypeArgs[1]));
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
            return remaining;
        }
        loop.Modified.Add((false, cursor));
        if (eviction is { Temporary: >= 0 }) loop.Modified.Add((false, eviction.Temporary));
        loop.Body.AddRange(code.GetRange(h, t - h));
        _retryScanPrefix = true;
        var loops = new Dictionary<int, Loop>
        {
            [loop.Cut] = TrackScan(loop, new(Generate, Applicable: Applicable, CollectionDestination: queue))
        };
        if (drain != null) loops.Add(drain.Cut, drain);
        return loops;
    }

    sealed record QueueEviction(Func<State, Val> Limit, int Skip, int Join, int Temporary);

    QueueEviction? ReadQueueEviction(QueueModel model, Frame f, List<Instruction> code, int h, int enqueue, int t, int b, int queue, int cursor)
    {
        bool Receiver(int at) => code[at].LoadsLocal && code[at].Local == queue;
        bool Member(int at, string name)
        {
            if (code[at].Code != Callvirt) return false;
            var call = world.Resolve(f.Method.M, MetadataTokens.EntityHandle(code[at].Operand));
            if (call.Key != model.Methods + name) return false;
            RequireFrameworkMember(call);
            return true;
        }
        int p = enqueue + 1;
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
        if (p + 4 > t - 4 || code[p].Code is not (Ble or Ble_s) ||
            !Receiver(p + 1) || !Member(p + 2, model.Remove)) return null;
        int skip = code[p].Pc, join = -1;
        int target = code[p].Target;
        p += 3;
        var discard = code[p++];
        // F# can store the ignored return in a scalar local and reuse it
        // after the loop. Forget its value at the header and check that no
        // operation in the loop (including the guard) observes that local.
        if (discard.Code != Pop && !(discard.StoresLocal && f.LocalRegion[discard.Local] < 0 &&
            code.GetRange(h, b - h).Count(x => x.Local == discard.Local) == 1)) return null;
        if (p + 3 == t - 4 && code[p].Code == Nop && code[p + 1].Code is Br or Br_s &&
            code[p + 1].Target == code[t - 4].Pc && code[p + 2].Code == Nop)
        {
            join = code[p + 1].Pc;
            p += 2;
        }
        if (target != code[p].Pc || p + (join < 0 ? 0 : 1) != t - 4) return null;
        return new(limit, skip, join, discard.StoresLocal ? discard.Local : -1);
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
