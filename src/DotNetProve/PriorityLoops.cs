using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // The entry at k is the pair originally enqueued at iteration k.
    // Keep the source memory from loop entry, even if the caller later
    // overwrites an input array. Removing an entry changes only its live bit.
    sealed record QueuePrefix(Val Length, Val Count, Func<Val, QueueEntry> At);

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
            !code[h].LoadsLocal || code[t - 5].Code != Callvirt) return null;
        int cursor = code[t].Local, queue = code[h].Local;
        bool Addressed(LoopLoad load) => (load.Local ? f.LocalRegion : f.ArgRegion)[load.Index] >= 0;
        if (Addressed(source) || f.LocalRegion[cursor] >= 0 || f.LocalRegion[queue] >= 0 ||
            f.LocalSlots[queue].Type?.StartsWith(PriorityQueueType + "<", StringComparison.Ordinal) != true) return null;
        var call = world.Resolve(f.Method.M, MetadataTokens.EntityHandle(code[t - 5].Operand));
        if (call.Key != PriorityMethods + "Enqueue(!0,!1)Void" || call.TypeArgs.Length != 2) return null;
        RequireFrameworkMember(call);

        // No hidden stores or additional control flow. Recognize the two
        // arguments independently so swapping payload and priority changes
        // the candidate. The original call must establish both equalities.
        int p = h + 1;
        List<LoopLoad> arrays = [source];
        Func<State, Val, Val>? Operand(string type)
        {
            if (p >= t - 5) return null;
            if (IntLiteral(code[p]) is int literal && type is "Int32" or "UInt32")
            {
                p++;
                return (_, _) => Smt.Const(unchecked((uint)literal), 32);
            }
            if (ReadLoopLoad(f, code, p) is not var (load, slot) || Addressed(load)) return null;
            p += load.Size;
            if (slot.Type == "array" && slot.Elem == type && p + 1 < t - 5 &&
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
        if (item == null || priority == null || p != t - 5) return null;
        var loop = new Loop(code[h].Pc, code[h - 1], code[t].Pc, code[b].End, -1);
        if (code.Any(x => x.Code.IsBranch() && x != code[b] &&
            (x.Target <= x.Pc || ControlFlow.EntersLoop(x.Target, loop.Header, loop.Test, loop.Exit)))) return null;

        bool Applicable(State state) =>
            state.Locals[cursor].K == 0 && arrays.All(a => WholeArray(a.Read(state)) != null) &&
            state.Locals[queue].Table is { Region: var region } &&
            state.Mem.TryGetValue(region, out string? name) && _priorityQueues.TryGetValue(name, out var initial) &&
            initial is { Prefix: null, Count.K: 0 } && initial.Entries.IsEmpty;

        Val Generate(LoopFacts facts)
        {
            State head = facts.Head;
            Val i = head.Locals[cursor], length = source.Read(head).Span!.Length;
            Val remaining = CounterFacts(facts, i, length, countdown);
            int region = head.Locals[queue].Table!.Region;
            QueueEntry At(Val k) => new(item(facts.Entry, k), priority(facts.Entry, k), Cond.True);
            if (facts.Assuming)
            {
                // The empty queue establishes the base case. At an arbitrary
                // header represent all earlier enqueues, in insertion order.
                RequireExactWitness("priority queue loop");
                _hasPriorityLoop = true;
                var prefix = new QueuePrefix(i, i, At);
                head.Mem = head.Mem.SetItem(region, QueueState([], i, prefix: prefix));
            }
            else
            {
                var current = _priorityQueues[head.Mem[region]];
                facts.Add(_s.Compare("=", current.Count, i));
                if (facts.BeforeStep is { } before)
                {
                    // Inserting appends to the finite tail without changing
                    // the prefix. Prove the new slot and the cursor advance.
                    if (current.Prefix == null || current.Entries is not [var added])
                        throw new Unsupported("a priority loop without a single append");
                    Val k = before[cursor];
                    var expected = At(k);
                    facts.Add(_s.Compare("=", current.Prefix.Length, k));
                    facts.Add(_s.Compare("=", i, _s.Binary("bvadd", k, OneIndex)));
                    facts.Add(added.Live);
                    facts.Add(_s.Compare("=", added.Element, expected.Element));
                    facts.Add(_s.Compare("=", added.Priority, expected.Priority));
                }
            }
            return remaining;
        }
        loop.Modified.Add((false, cursor));
        loop.Body.AddRange(code.GetRange(h, t - h));
        _retryScanPrefix = true;
        return new() { [loop.Cut] = TrackScan(loop, new(Generate, Applicable: Applicable, CollectionDestination: queue)) };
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
