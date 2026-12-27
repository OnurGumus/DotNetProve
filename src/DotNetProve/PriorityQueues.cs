using System.Collections.Immutable;

sealed partial class Proof
{
    const string PriorityQueueType = "System.Collections.Generic.PriorityQueue`2";
    const string PriorityMethods = PriorityQueueType + "::";

    // A position identifies an enqueue, even when both payload and key are
    // duplicates. Each version has its own choice among tied minima. Reads
    // share that choice until a mutation, including reads through aliases.
    sealed record QueueEntry(Val Element, Val Priority, Cond Live);
    static Val PrefixPosition => Smt.Const(uint.MaxValue, 32);
    sealed record QueueVersion(ImmutableArray<QueueEntry> Entries, Val Count, Val Choice, QueuePrefix? Prefix, Val? Position);
    readonly Dictionary<string, QueueVersion> _priorityQueues = new();
    readonly List<(string Choice, string Unique)> _priorityReads = new();

    string QueueState(ImmutableArray<QueueEntry> entries, Val count, Val? choice = null, QueuePrefix? prefix = null, Val? position = null)
    {
        string version = "priority" + _priorityQueues.Count;
        if (choice == null && entries.Length > (prefix == null ? 1 : 0))
            choice = _s.Fresh(version + "_choice", 32);
        if (prefix != null)
        {
            position ??= _s.Fresh(version + "_index", 32);
            _inferredOrderState.Add(position.Smt);
            if (choice != null) _inferredOrderState.Add(choice.Smt);
        }
        _priorityQueues.Add(version, new(entries, count, choice ?? Smt.Const(0, 32), prefix, position));
        return version;
    }

    // Pad shorter paths with absent entries. Selecting the old choice
    // along with the entries preserves an earlier Peek across a join.
    string JoinQueues(Cond c, string left, string right)
    {
        if (!_priorityQueues.TryGetValue(left, out var a) || !_priorityQueues.TryGetValue(right, out var b))
            throw new Unsupported("a priority queue after an unknown write");
        QueueEntry Join(QueueEntry x, QueueEntry y) =>
            new(_s.Ite(c, x.Element, y.Element), _s.Ite(c, x.Priority, y.Priority),
                _s.Or(_s.And(c, x.Live), _s.And(_s.Not(c), y.Live)));
        var prefix = a.Prefix;
        if (prefix != b.Prefix)
        {
            if (a.Prefix is not { } x || b.Prefix is not { } y)
                throw new Unsupported("a priority queue prefix meets a different queue shape");
            prefix = new(_s.Ite(c, x.Length, y.Length), _s.Ite(c, x.Count, y.Count), k => Join(x.At(k), y.At(k)),
                _s.Ite(c, x.Removed ?? PrefixPosition, y.Removed ?? PrefixPosition));
        }
        var entries = ImmutableArray.CreateBuilder<QueueEntry>(Math.Max(a.Entries.Length, b.Entries.Length));
        for (int i = 0; i < entries.Capacity; i++)
        {
            if (i >= a.Entries.Length)
                entries.Add(b.Entries[i] with { Live = _s.And(_s.Not(c), b.Entries[i].Live) });
            else if (i >= b.Entries.Length)
                entries.Add(a.Entries[i] with { Live = _s.And(c, a.Entries[i].Live) });
            else
                entries.Add(Join(a.Entries[i], b.Entries[i]));
        }
        return QueueState(entries.MoveToImmutable(), _s.Ite(c, a.Count, b.Count), _s.Ite(c, a.Choice, b.Choice),
            prefix, prefix == null ? null : _s.Ite(c, a.Position!, b.Position!));
    }

    (Val Element, Val Priority, Val Index) Minimum(QueueVersion queue, Slot element, Slot priority, Cond path)
    {
        Val value = ZeroScalar(element), key = ZeroScalar(priority), index = Smt.Const(0, 32);
        // Give the read a name so a witness can be checked independently
        // of unused or unrelated tied queues on the same path.
        Val choice = queue.Choice.K == null ? _s.Name(queue.Choice.Smt, 32) : queue.Choice;
        Cond found = Cond.False, tied = Cond.False;
        for (int i = 0; i < queue.Entries.Length; i++)
        {
            var entry = queue.Entries[i];
            // Joining unequal tails can add padding. Give the last
            // candidate (the prefix minimum) a stable, disjoint position.
            Val position = queue.Prefix != null && i == queue.Entries.Length - 1
                ? PrefixPosition : Smt.Const((uint)i, 32);
            Cond lower = _s.Compare(priority.Signed ? "bvslt" : "bvult", entry.Priority, key);
            Cond equal = _s.Compare("=", entry.Priority, key);
            Cond prefer = _s.And(equal, _s.Compare("=", choice, position));
            Cond replace = _s.And(entry.Live, _s.Or(_s.Not(found), _s.Or(lower, prefer)));
            tied = _s.Or(_s.And(tied, _s.Not(_s.And(entry.Live, lower))),
                _s.And(found, _s.And(entry.Live, equal)));
            value = _s.Ite(replace, entry.Element, value);
            key = _s.Ite(replace, entry.Priority, key);
            index = _s.Ite(replace, position, index);
            found = _s.Or(found, entry.Live);
        }
        if (tied.K != false && queue.Prefix == null)
        {
            RequireExactWitness("priority queue ties");
            _priorityReads.Add((choice.Smt, $"(assert (=> {path.Smt} (not {tied.Smt})))\n"));
        }
        return (value, key, index);
    }

    // Ties allow any minimum. Only use the stronger, unique-minimum
    // condition to confirm a failure, never to establish a proof.
    HashSet<int> ConfirmPriorityFailures(string defs, Dictionary<int, (string Answer, string Model)> answers,
        int seconds, string inputs)
    {
        HashSet<int> ambiguous = [];
        var reads = _priorityReads.Select(r => (Depends: QuestionReach(defs, [r.Choice]), r.Unique)).ToArray();
        foreach (int i in answers.Keys.Where(i => answers[i].Answer == "sat").ToArray())
        {
            string unique = string.Concat(reads.Where(r => r.Depends(_obligations[i])).Select(r => r.Unique));
            if (unique.Length == 0) continue;
            var trial = Ask(defs + unique, [i], "(check-sat)", seconds, inputs, out var error);
            if (error != null) throw new Unsupported(error);
            if (trial[i].Answer == "sat") answers[i] = trial[i];
            else ambiguous.Add(i);
        }
        return ambiguous;
    }

    void CheckPriorityTypes(Callee call, string[] types)
    {
        RequireFrameworkMember(call);
        if (!call.HasThis || call.MethodArgs.Length != 0 || types.Length != 2 ||
            types.Any(t => t is not ("Int32" or "UInt32" or "Int64" or "UInt64")))
            throw new Unsupported("a priority queue without 32-bit or 64-bit integer elements and priorities");
        if (_indices.Count != 0) throw new Unsupported("a priority queue inside a quantified predicate");
    }

    bool NewPriorityQueue(Callee call, State st, Frame f, int pc)
    {
        if (!call.Key.StartsWith(PriorityMethods, StringComparison.Ordinal)) return false;
        CheckPriorityTypes(call, call.TypeArgs.Select(t => Subst(t, f.TypeArgs)).ToArray());
        Val zero = Smt.Const(0, 32);
        if (call.Key == PriorityMethods + ".ctor(Int32)Void")
            NumericGuard(st, _s.Compare("bvsge", PopNumber(st), zero), "negative priority queue capacity",
                f, pc, "System.ArgumentOutOfRangeException");
        else if (call.Key != PriorityMethods + ".ctor()Void")
            throw new Unsupported("a priority queue constructor with a comparer or source");
        st.Stack.Add(MakeTable(QueueState([], zero), true, ref st.Mem, exact: true));
        return true;
    }

    bool PriorityMember(Callee call, string[] types, State st, Frame f, int pc)
    {
        if (!call.Key.StartsWith(PriorityMethods, StringComparison.Ordinal)) return false;
        CheckPriorityTypes(call, types);
        string op = call.Key[PriorityMethods.Length..];
        bool insertFirst = op == "EnqueueDequeue(!0,!1)!0";
        bool removeFirst = op == "DequeueEnqueue(!0,!1)!0";
        bool enqueue = op == "Enqueue(!0,!1)Void" || insertFirst || removeFirst;
        bool attempt = op is "TryPeek(!0&,!1&)Boolean" or "TryDequeue(!0&,!1&)Boolean";
        if (!enqueue && !attempt && op is not ("Peek()!0" or "Dequeue()!0" or "get_Count()Int32" or "Clear()Void"))
            throw new Unsupported("priority queue member " + op);
        Val? second = enqueue || attempt ? PopNumber(st) : null;
        Val? first = enqueue || attempt ? PopNumber(st) : null;
        var receiver = PopNumber(st);
        NumericGuard(st, _s.Not(Smt.NullOf(receiver)), "calls a null priority queue", f, pc, "System.NullReferenceException");
        if (st.Path.K == false) return true;
        if (receiver.Table is not { Region: >= 0 } table || !st.Mem.TryGetValue(table.Region, out var version) ||
            !_priorityQueues.TryGetValue(version, out var queue))
            throw new Unsupported("a priority queue with unknown contents");
        Val zero = Smt.Const(0, 32);
        void Write(ImmutableArray<QueueEntry> entries, Val count, Cond writes, QueuePrefix? prefix = null)
        {
            if (_frames.Count != 0)
                CheckWrite(st, table.Region, Smt.Const(0, 64), _s.Resize(_s.FromCond(writes), 64, false), f.Method, pc, f.Caller);
            string next = QueueState(entries, count, prefix: prefix);
            st.Mem = st.Mem.SetItem(table.Region, next);
            queue = _priorityQueues[next];
        }
        if (op == "get_Count()Int32")
        {
            st.Stack.Add(queue.Count);
            return true;
        }
        if (op == "Clear()Void")
        {
            Write([], zero, Cond.True);
            return true;
        }

        void Insert() => Write(queue.Entries.Add(new(first!, second!, Cond.True)),
            _s.Binary("bvadd", queue.Count, Smt.Const(1, 32)), Cond.True, queue.Prefix);

        // EnqueueDequeue selects from the augmented queue, even when the
        // original queue was empty. DequeueEnqueue requires an old minimum.
        if (op == "Enqueue(!0,!1)Void")
        {
            if (f.NoAlloc) Allocates(st, "calls " + Short(call.Key), f, pc);
            Insert();
            return true;
        }
        if (insertFirst) Insert();
        Slot element = SlotOf(types[0]), priority = SlotOf(types[1]);
        Cond found = _s.NonZero(queue.Count);
        if (!attempt)
            NumericGuard(st, found, "reads an empty priority queue", f, pc, "System.InvalidOperationException");
        if (st.Path.K == false) return true;
        // The best remaining prefix entry competes with any later inserts.
        var candidates = queue;
        var prefix = queue.Prefix;
        if (prefix != null)
        {
            var best = PrefixMinimum(prefix, queue.Position!, priority, st, f);
            candidates = queue with { Entries = queue.Entries.Add(best) };
        }
        var (item, key, index) = Minimum(candidates, element, priority, st.Path);
        if (insertFirst || removeFirst || op is "Dequeue()!0" or "TryDequeue(!0&,!1&)Boolean")
        {
            var remaining = queue.Entries.Select((entry, i) => entry with
            {
                Live = _s.And(entry.Live, _s.Not(_s.Compare("=", index, Smt.Const((uint)i, 32))))
            }).Where(entry => entry.Live.K != false).ToImmutableArray();
            if (prefix is { } old)
            {
                Val removed = queue.Position!;
                Cond take = _s.And(found, _s.Compare("=", index, PrefixPosition));
                QueueEntry At(Val k)
                {
                    var entry = old.At(k);
                    return entry with { Live = _s.And(entry.Live, _s.Not(_s.And(take, _s.Compare("=", removed, k)))) };
                }
                prefix = old with
                {
                    Count = _s.Binary("bvsub", old.Count, _s.FromCond(take)), At = At,
                    Removed = _s.Ite(take, removed, PrefixPosition)
                };
            }
            Write(remaining, _s.Binary("bvsub", queue.Count, _s.FromCond(found)), found, prefix);
            if (removeFirst) Insert();
        }
        if (attempt)
        {
            if (first!.Ref is not { } dst || second!.Ref is not { } rank)
                throw new Unsupported("a priority queue lookup without two out addresses");
            Store(st, dst, item, element.Bits / 8, f, pc, element);
            Store(st, rank, key, priority.Bits / 8, f, pc, priority);
            st.Stack.Add(_s.FromCond(found));
        }
        else st.Stack.Add(item);
        return true;
    }
}
