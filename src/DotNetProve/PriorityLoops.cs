using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // The entry at k is the pair originally enqueued at iteration k.
    // Keep the source memory from loop entry, even if the caller later
    // overwrites an input array. Removing an entry changes only its live bit.
    // Removed records which old slot a new entry may take on this step.
    sealed record QueuePrefix(Val Length, Val Count, Func<Val, QueueEntry> At, Val? Removed = null);

    bool _hasPriorityLoop;

    Dictionary<int, Loop>? PriorityLoop(Frame f)
    {
        if (Bound != null || !f.LocalSlots.Any(x => x.Type?.StartsWith(PriorityQueueType + "<", StringComparison.Ordinal) == true)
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
            f.LocalSlots[queue].Type?.StartsWith(PriorityQueueType + "<", StringComparison.Ordinal) != true) return null;
        int enqueue = code.FindIndex(h + 1, t - h - 4, x => x.Code == Callvirt);
        if (enqueue < 0) return null;
        var call = world.Resolve(f.Method.M, MetadataTokens.EntityHandle(code[enqueue].Operand));
        if (call.Key != PriorityMethods + "Enqueue(!0,!1)Void" || call.TypeArgs.Length != 2) return null;
        RequireFrameworkMember(call);

        // No hidden stores or additional control flow. Recognize the two
        // arguments independently so swapping payload and priority changes
        // the candidate. The original call must establish both equalities.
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
            if (type is not ("Int32" or "UInt32" or "Int64" or "UInt64") || slot != ScalarSlot(type)) return null;
            if (load.Local && load.Index == cursor) return (_, k) => k;
            return (state, _) => load.Read(state);
        }
        var item = Operand(call.TypeArgs[0]);
        var priority = Operand(call.TypeArgs[1]);
        if (item == null || priority == null || p != enqueue) return null;
        QueueEviction? eviction = null;
        if (enqueue != t - 5)
        {
            eviction = ReadQueueEviction(f, code, h, enqueue, t, b, queue, cursor);
            if (eviction == null) return null;
        }
        // Only the branch around a removal and the F# join for the
        // ignored result may enter the middle of the body.
        var loop = new Loop(code[h].Pc, code[h - 1], code[t].Pc, code[b].End, -1);
        if (code.Any(x => x.Code.IsBranch() && x != code[b] && x.Pc != eviction?.Skip && x.Pc != eviction?.Join &&
            (x.Target <= x.Pc || ControlFlow.EntersLoop(x.Target, loop.Header, loop.Test, loop.Exit)))) return null;

        bool Applicable(State state) =>
            state.Locals[cursor].K == 0 && arrays.All(a => WholeArray(a.Read(state)) != null) &&
            state.Locals[queue].Table is { Region: var region } &&
            state.Mem.TryGetValue(region, out string? name) && _priorityQueues.TryGetValue(name, out var initial) &&
            initial is { Prefix: null, Count.K: 0 } && initial.Entries.IsEmpty;

        RetainedQueue? retained = null;
        Val Generate(LoopFacts facts)
        {
            State head = facts.Head;
            Val i = head.Locals[cursor], length = source.Read(head).Span!.Length;
            Val remaining = CounterFacts(facts, i, length, countdown);
            int region = head.Locals[queue].Table!.Region;
            QueueEntry At(Val k) => new(item(facts.Entry, k), priority(facts.Entry, k), Cond.True);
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
                RequireExactWitness("priority queue loop");
                _hasPriorityLoop = true;
                var prefix = new QueuePrefix(i, i, At);
                if (eviction != null)
                {
                    retained = RetainEntries(facts, i, count, At, SlotOf(call.TypeArgs[1]));
                    prefix = retained.Prefix;
                }
                head.Mem = head.Mem.SetItem(region, QueueState([], count, prefix: prefix));
            }
            else
            {
                var current = _priorityQueues[head.Mem[region]];
                facts.Add(_s.Compare("=", current.Count, count));
                if (facts.BeforeStep is { } before)
                {
                    // Check the appended pair, any eviction and the cursor advance.
                    if (current.Prefix == null || current.Entries is not [var added])
                        throw new Unsupported("a priority loop without a single append");
                    Val k = before[cursor];
                    var expected = At(k);
                    facts.Add(_s.Compare("=", current.Prefix.Length, k));
                    facts.Add(_s.Compare("=", i, _s.Binary("bvadd", k, OneIndex)));
                    if (eviction == null) facts.Add(added.Live);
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
        return new() { [loop.Cut] = TrackScan(loop, new(Generate, Applicable: Applicable, CollectionDestination: queue)) };
    }

    sealed record QueueEviction(Func<State, Val> Limit, int Skip, int Join, int Temporary);

    QueueEviction? ReadQueueEviction(Frame f, List<Instruction> code, int h, int enqueue, int t, int b, int queue, int cursor)
    {
        bool Receiver(int at) => code[at].LoadsLocal && code[at].Local == queue;
        bool Member(int at, string name)
        {
            if (code[at].Code != Callvirt) return false;
            var call = world.Resolve(f.Method.M, MetadataTokens.EntityHandle(code[at].Operand));
            if (call.Key != PriorityMethods + name) return false;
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
            !Receiver(p + 1) || !Member(p + 2, "Dequeue()!0")) return null;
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

    QueueEntry PrefixMinimum(QueuePrefix prefix, Val position, Slot priority, State st, Frame f)
    {
        // A nonempty finite set always has a minimum. The selected index
        // is otherwise arbitrary, including in the presence of equal keys.
        var winner = prefix.At(position);
        Cond present = _s.NonZero(prefix.Count);
        _s.NoteAccess(position.Smt);
        var valid = _s.And(_s.Compare("bvult", position, prefix.Length), winner.Live);
        var minimal = Quantify(ZeroIndex, prefix.Length, st, f, false, false, (k, _) =>
        {
            var other = prefix.At(k);
            return _s.Or(_s.Not(other.Live), _s.Compare(priority.Signed ? "bvsle" : "bvule",
                winner.Priority, other.Priority));
        });
        st.Path = _s.And(st.Path, _s.Or(_s.Not(present), _s.And(valid, minimal)));
        return winner with { Live = present };
    }
}
