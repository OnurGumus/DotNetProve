using System.Collections.Immutable;

sealed partial class Proof
{
    const string TextValuePair = "System.ValueTuple`2<String,Int32>";
    const string TextReferencePair = "System.Tuple`2<String,Int32>";
    const string PriorityQueueType = "System.Collections.Generic.PriorityQueue`2";

    // The same versioned collection and loop induction work for all three
    // orders. Only priority queues need a key and a choice on ties.
    sealed record QueueModel(string Type, string Name, string Insert, string Remove, string TryRemove)
    {
        public static readonly QueueModel Fifo = new(QueueType, "queue", "Enqueue(!0)Void", "Dequeue()!0", "TryDequeue(!0&)Boolean");
        public static readonly QueueModel Lifo = new(StackType, "stack", "Push(!0)Void", "Pop()!0", "TryPop(!0&)Boolean");
        public static readonly QueueModel Pairs = new(StackType, "stack of pairs", "Push(!0)Void", "Pop()!0", "TryPop(!0&)Boolean");
        public static readonly QueueModel Priority = new(PriorityQueueType, "priority queue", "Enqueue(!0,!1)Void",
            "Dequeue()!0", "TryDequeue(!0&,!1&)Boolean");
        public string Methods { get; } = Type + "::";
        public bool Keyed => this == Priority;
        public string TryRead => Keyed ? "TryPeek(!0&,!1&)Boolean" : "TryPeek(!0&)Boolean";

        public static QueueModel? ForType(string? type)
        {
            if (type == null) return null;
            if (type.StartsWith(PriorityQueueType + "<", StringComparison.Ordinal)) return Priority;
            if (!QueueOrStack(type) || FunctionalTypes(type) is not [var element] || !Integer(element)) return null;
            return OpenName(type) == QueueType ? Fifo : Lifo;
        }

        public static QueueModel? ForCall(string key, string[] types)
        {
            if (key.StartsWith(PriorityQueueType + "::", StringComparison.Ordinal)) return Priority;
            if (key.StartsWith(StackType + "::", StringComparison.Ordinal) && types is [TextValuePair or TextReferencePair])
                return Pairs;
            if (!QueueStackSite(key) || types is not [var element] || !Integer(element)) return null;
            return key.StartsWith(QueueType + "::", StringComparison.Ordinal) ? Fifo : Lifo;
        }

        public static bool Integer(string type) => type is "Int32" or "UInt32" or "Int64" or "UInt64";
    }

    // Positions distinguish repeated insertions. A version contains an
    // inferred prefix and the explicit insertions that follow it. Reads
    // share one choice among tied minima until the next mutation.
    sealed record QueueEntry(Val Element, Val Priority, Cond Live);
    static Val PrefixPosition => Smt.Const(uint.MaxValue, 32);
    sealed record QueueVersion(QueueModel Model, ImmutableArray<QueueEntry> Entries, Val Count, Val Choice, QueuePrefix? Prefix, Val? Position);
    readonly Dictionary<string, QueueVersion> _queues = new();

    string QueueState(QueueModel model, ImmutableArray<QueueEntry> entries, Val count, Val? choice = null, QueuePrefix? prefix = null, Val? position = null)
    {
        string version = (model.Keyed ? "priority" : "queue") + _queues.Count;
        if (model.Keyed && choice == null && entries.Length > (prefix == null ? 1 : 0))
            choice = _s.Fresh(version + "_choice", 32);
        if (model.Keyed && prefix != null)
        {
            position ??= _s.Fresh(version + "_index", 32);
            _inferredOrderState.Add(position.Smt);
            if (choice != null) _inferredOrderState.Add(choice.Smt);
        }
        _queues.Add(version, new(model, entries, count, choice ?? Smt.Const(0, 32), prefix, position));
        return version;
    }

    // Pad shorter paths with absent entries. Selecting the old choice
    // along with the entries preserves an earlier Peek across a join.
    string JoinQueues(Cond c, string left, string right)
    {
        if (!_queues.TryGetValue(left, out var a) || !_queues.TryGetValue(right, out var b) || a.Model != b.Model)
            throw new Unsupported("a queue or stack after an unknown write");
        if (a.Model == QueueModel.Pairs)
            throw new Unsupported("different stack contents meet at a branch");
        QueueEntry Join(QueueEntry x, QueueEntry y) =>
            new(_s.Ite(c, x.Element, y.Element), _s.Ite(c, x.Priority, y.Priority),
                _s.Or(_s.And(c, x.Live), _s.And(_s.Not(c), y.Live)));
        PartitionSide? partition = null;
        var prefix = a.Prefix;
        if (prefix != b.Prefix)
        {
            if (a.Prefix is { } x && b.Prefix is { } y)
                prefix = new(_s.Ite(c, x.Length, y.Length), _s.Ite(c, x.Count, y.Count), k => Join(x.At(k), y.At(k)),
                    _s.Ite(c, x.Removed ?? PrefixPosition, y.Removed ?? PrefixPosition));
            else
            {
                // An empty range can skip its loop entirely. No position
                // of the inferred FIFO prefix is live on that path.
                var empty = a.Prefix == null ? a : b;
                if (a.Model != QueueModel.Fifo || !empty.Entries.IsEmpty || empty.Count.K != 0)
                    throw new Unsupported("a queue or stack prefix meets a different collection shape");
                var present = a.Prefix == null ? _s.Not(c) : c;
                if (_partitionVersions.TryGetValue(a.Prefix == null ? right : left, out var side))
                    partition = side with { Present = _s.And(present, side.Present) };
                var p = (a.Prefix ?? b.Prefix)!;
                prefix = p with { Length = _s.Ite(present, p.Length, ZeroIndex), Count = _s.Ite(present, p.Count, ZeroIndex) };
            }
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
        string joined = QueueState(a.Model, entries.MoveToImmutable(), _s.Ite(c, a.Count, b.Count), _s.Ite(c, a.Choice, b.Choice),
            prefix, a.Position == null ? null : _s.Ite(c, a.Position, b.Position!));
        if (partition != null) _partitionVersions.Add(joined, partition);
        return joined;
    }

    // Prefix entries precede every explicit insertion. A FIFO removal
    // shortens the prefix from the left, a LIFO removal from the right.
    // Branch joins may leave inactive positions anywhere in the tail.
    (Val Element, Val Priority, Val Index) OrderedHead(QueueVersion queue, Slot element)
    {
        bool stack = queue.Model == QueueModel.Lifo;
        Val value = ZeroScalar(element), index = PrefixPosition;
        if (queue.Prefix is { } prefix)
        {
            Val k = stack ? _s.Binary("bvsub", prefix.Count, OneIndex)
                          : _s.Binary("bvsub", prefix.Length, prefix.Count);
            value = _s.Ite(_s.NonZero(prefix.Count), prefix.At(k).Element, value);
        }
        // Let the preferred end overwrite the other candidates last.
        Cond useTail = stack || queue.Prefix == null ? Cond.True : _s.Not(_s.NonZero(queue.Prefix.Count));
        for (int step = 0; step < queue.Entries.Length; step++)
        {
            int i = stack ? step : queue.Entries.Length - 1 - step;
            var entry = queue.Entries[i];
            Cond choose = _s.And(useTail, entry.Live);
            value = _s.Ite(choose, entry.Element, value);
            index = _s.Ite(choose, Smt.Const((uint)i, 32), index);
        }
        return (value, ZeroIndex, index);
    }

    (Val Element, Val Priority, Val Index) PriorityHead(QueueVersion queue, Slot element, Slot priority, State st, Frame f)
    {
        if (queue.Prefix is { } prefix)
        {
            var best = PrefixMinimum(prefix, queue.Position!, priority, st, f);
            queue = queue with { Entries = queue.Entries.Add(best) };
        }
        return Minimum(queue, element, priority, st.Path);
    }

    void CheckQueueTypes(QueueModel model, Callee call, string[] types)
    {
        RequireFrameworkMember(call);
        if (!call.HasThis || call.MethodArgs.Length != 0 || types.Length != (model.Keyed ? 2 : 1) ||
            model != QueueModel.Pairs && !QueueModel.Integer(types[0]) || model.Keyed && !QueueModel.Integer(types[1]) && types[1] != PairPriority)
            throw new Unsupported($"a {model.Name} without 32-bit or 64-bit integer elements" + (model.Keyed ? " and integer or Int32 pair priorities" : ""));
        if (_indices.Count != 0) throw new Unsupported($"a {model.Name} inside a quantified predicate");
    }

    int _pairChecksLeft;
    bool DeadPairPath(State st)
    {
        if (st.Path.K != null || _pairChecksLeft <= 0) return false;
        _pairChecksLeft--;
        return Answer(st.Path, limitMs: 150) == "unsat";
    }

    bool NewQueue(Callee call, State st, Frame f, int pc)
    {
        if (!QueueStackSite(call.Key) && !call.Key.StartsWith(PriorityQueueType + "::", StringComparison.Ordinal)) return false;
        var types = call.TypeArgs.Select(t => Subst(t, f.TypeArgs)).ToArray();
        if (QueueModel.ForCall(call.Key, types) is not { } model) return false;
        CheckQueueTypes(model, call, types);
        Val zero = ZeroIndex;
        if (call.Key == model.Methods + ".ctor(Int32)Void")
            NumericGuard(st, _s.Compare("bvsge", PopNumber(st), zero), $"negative {model.Name} capacity",
                f, pc, "System.ArgumentOutOfRangeException");
        else if (call.Key != model.Methods + ".ctor()Void")
            throw new Unsupported(model.Keyed ? "a priority queue constructor with a comparer or source"
                : $"a {model.Name} constructor with a source");
        if (model == QueueModel.Pairs) _pairChecksLeft = 64;
        st.Stack.Add(MakeTable(QueueState(model, [], zero), true, ref st.Mem, exact: true));
        return true;
    }

    bool QueueMember(Callee call, string[] types, State st, Frame f, int pc)
    {
        if (QueueModel.ForCall(call.Key, types) is not { } model) return false;
        CheckQueueTypes(model, call, types);
        string op = call.Key[model.Methods.Length..];
        bool insertFirst = model.Keyed && op == "EnqueueDequeue(!0,!1)!0";
        bool removeFirst = model.Keyed && op == "DequeueEnqueue(!0,!1)!0";
        bool enqueue = op == model.Insert || insertFirst || removeFirst;
        bool attempt = op == model.TryRead || op == model.TryRemove;
        if (!enqueue && !attempt && op != model.Remove && op is not ("Peek()!0" or "get_Count()Int32" or "Clear()Void"))
            throw new Unsupported(model.Name + " member " + op);
        Val? second = model.Keyed && (enqueue || attempt) ? PopNumber(st) : null;
        if (model.Keyed && enqueue && types[1] == PairPriority) second = PairKey(second!);
        Val? first = enqueue || attempt ? PopNumber(st) : null;
        var receiver = PopNumber(st);
        NumericGuard(st, _s.Not(Smt.NullOf(receiver)), $"calls a null {model.Name}", f, pc, "System.NullReferenceException");
        if (st.Path.K == false) return true;
        if (receiver.Table is not { Region: >= 0 } table || !st.Mem.TryGetValue(table.Region, out var version) ||
            !_queues.TryGetValue(version, out var queue) || queue.Model != model)
            throw new Unsupported($"a {model.Name} with unknown contents");
        Val zero = Smt.Const(0, 32);
        void Write(ImmutableArray<QueueEntry> entries, Val count, Cond writes, QueuePrefix? prefix = null)
        {
            if (_frames.Count != 0)
                CheckWrite(st, table.Region, Smt.Const(0, 64), _s.Resize(_s.FromCond(writes), 64, false), f.Method, pc, f.Caller);
            string next = QueueState(model, entries, count, prefix: prefix);
            st.Mem = st.Mem.SetItem(table.Region, next);
            queue = _queues[next];
        }
        // A symbolic token can appear to push or pop on a path excluded
        // by the spec. Discard only proven dead paths before a later join.
        if (model == QueueModel.Pairs && DeadPairPath(st))
        {
            st.Path = Cond.False;
            return true;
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

        void Insert() => Write(queue.Entries.Add(new(first!, second ?? ZeroIndex, Cond.True)),
            _s.Binary("bvadd", queue.Count, Smt.Const(1, 32)), Cond.True, queue.Prefix);

        // EnqueueDequeue selects from the augmented queue, even when the
        // original queue was empty. DequeueEnqueue requires an old minimum.
        if (op == model.Insert)
        {
            if (f.NoAlloc) Allocates(st, "calls " + Short(call.Key), f, pc);
            Insert();
            return true;
        }
        if (model == QueueModel.Pairs)
        {
            // No conditional entries or summaries for non-scalar elements.
            if (attempt) throw new Unsupported("a stack of pairs with an out parameter");
            NumericGuard(st, _s.NonZero(queue.Count), "reads an empty stack", f, pc, "System.InvalidOperationException");
            if (st.Path.K == false) return true;
            st.Stack.Add(queue.Entries[^1].Element);
            if (op == model.Remove)
                Write(queue.Entries.RemoveAt(queue.Entries.Length - 1), _s.Binary("bvsub", queue.Count, OneIndex), Cond.True);
            return true;
        }
        if (insertFirst) Insert();
        Slot element = SlotOf(types[0]);
        Cond found = _s.NonZero(queue.Count);
        if (!attempt)
            NumericGuard(st, found, $"reads an empty {model.Name}", f, pc, "System.InvalidOperationException");
        if (st.Path.K == false) return true;
        var prefix = queue.Prefix;
        var (item, key, index) = model.Keyed
            ? PriorityHead(queue, element, PrioritySlot(types[1]), st, f)
            : OrderedHead(queue, element);
        if (insertFirst || removeFirst || op == model.Remove || op == model.TryRemove)
        {
            var remaining = queue.Entries.Select((entry, i) => entry with
            {
                Live = _s.And(entry.Live, _s.Not(_s.Compare("=", index, Smt.Const((uint)i, 32))))
            }).Where(entry => prefix != null || entry.Live.K != false).ToImmutableArray();
            if (prefix is { } old)
            {
                Cond take = _s.And(found, _s.Compare("=", index, PrefixPosition));
                prefix = old with { Count = _s.Binary("bvsub", old.Count, _s.FromCond(take)) };
                if (queue.Position is { } removed)
                {
                    QueueEntry At(Val k)
                    {
                        var entry = old.At(k);
                        return entry with { Live = _s.And(entry.Live, _s.Not(_s.And(take, _s.Compare("=", removed, k)))) };
                    }
                    prefix = prefix with { At = At, Removed = _s.Ite(take, removed, PrefixPosition) };
                }
            }
            Write(remaining, _s.Binary("bvsub", queue.Count, _s.FromCond(found)), found, prefix);
            if (removeFirst) Insert();
        }
        if (attempt)
        {
            if (first!.Ref is not { } dst)
                throw new Unsupported($"a {model.Name} lookup without an out address");
            Store(st, dst, item, element.Bits / 8, f, pc, element);
            if (model.Keyed)
            {
                if (second!.Ref is not { } rank) throw new Unsupported("a priority queue lookup without two out addresses");
                Slot priority = SlotOf(types[1]);
                if (types[1] == PairPriority) key = _s.Ite(found, PairKey(key), Smt.Const(0, 64));
                Store(st, rank, key, priority.Bits / 8, f, pc, priority);
            }
            st.Stack.Add(_s.FromCond(found));
        }
        else st.Stack.Add(item);
        return true;
    }
}
