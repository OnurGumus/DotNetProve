sealed partial class Proof
{
    // A retention step needs only the earlier partition and the minimum
    // comparison at the evicted position and the goal's arbitrary index.
    readonly HashSet<string> _priorityPredicates = [];
    readonly HashSet<string> _priorityPositions = [];

    // A slot identifies one surviving enqueue, including when both the
    // payload and the key are duplicated. The inverse prevents two live
    // indices from claiming the same slot. The cutoff separates discarded
    // priorities from those still in the queue, allowing ties on either side.
    sealed record RetainedQueue(QueuePrefix Prefix, Func<Val, Val> SlotAt,
        Func<Val, Val> Owner, Val Cutoff, Slot Priority);

    RetainedQueue RetainEntries(LoopFacts facts, Val length, Val count, Func<Val, QueueEntry> at, Slot priority)
    {
        string name = $"retain{_queues.Count}";
        var slot = QueueIndexMap(name + "_slot");
        var owner = QueueIndexMap(name + "_owner");
        var cutoff = _s.Fresh(name + "_cutoff", priority.Bits);
        _inferredOrderState.Add(cutoff.Smt);
        QueueEntry Entry(Val k) => at(k) with { Live = _s.Compare("bvult", slot(k), count) };
        var retained = new RetainedQueue(new(length, count, Entry), slot, owner, cutoff, priority);
        RetentionFacts(facts, retained);
        return retained;
    }

    void RetentionFacts(LoopFacts facts, RetainedQueue state)
    {
        string le = state.Priority.Signed ? "bvsle" : "bvule";
        var prefix = state.Prefix;
        var partition = facts.All(ZeroIndex, prefix.Length, k =>
        {
            var entry = prefix.At(k);
            var slot = state.SlotAt(k);
            var kept = _s.And(_s.Compare("bvult", slot, prefix.Count), _s.Compare("=", state.Owner(slot), k));
            var discarded = _s.And(_s.Compare("bvult", prefix.Count, prefix.Length), _s.Compare("=", slot, PrefixPosition));
            return _s.Or(
                _s.And(entry.Live, _s.And(kept, _s.Compare(le, state.Cutoff, entry.Priority))),
                _s.And(_s.Not(entry.Live), _s.And(discarded, _s.Compare(le, entry.Priority, state.Cutoff))));
        });
        _priorityPredicates.Add(partition.Smt);
        facts.Add(partition);
    }

    void CheckRetention(LoopFacts facts, RetainedQueue before, QueuePrefix after, QueueEntry added, Val length, Val count)
    {
        // When full, the new entry either loses immediately or takes
        // the evicted entry's slot. Growing the queue creates a new slot.
        var old = before.Prefix;
        Val removed = after.Removed ?? PrefixPosition;
        Cond grew = _s.Compare("bvult", old.Count, count);
        Val free = _s.Ite(grew, old.Count, before.SlotAt(removed));
        Val SlotAt(Val k) => _s.Ite(_s.Compare("=", k, old.Length),
            _s.Ite(added.Live, free, PrefixPosition),
            _s.Ite(_s.Compare("=", k, removed), PrefixPosition, before.SlotAt(k)));
        Val Owner(Val slot) => _s.Ite(_s.And(added.Live, _s.Compare("=", slot, free)),
            old.Length, before.Owner(slot));
        QueueEntry At(Val k)
        {
            var entry = after.At(k);
            Cond last = _s.Compare("=", k, old.Length);
            return new(_s.Ite(last, added.Element, entry.Element), _s.Ite(last, added.Priority, entry.Priority),
                _s.Or(_s.And(last, added.Live), _s.And(_s.Not(last), entry.Live)));
        }
        var priority = before.Priority;
        Val least = Smt.Const(priority.Signed ? 1UL << (priority.Bits - 1) : 0, priority.Bits);
        Val evicted = _s.Ite(added.Live, old.At(removed).Priority, added.Priority);
        // The incoming key can lose to every previously discarded key.
        // Preserve the greater cutoff in that case, including a zero limit.
        Val cutoff = _s.Ite(grew, least, _s.Ite(
            _s.Compare(priority.Signed ? "bvslt" : "bvult", evicted, before.Cutoff), before.Cutoff, evicted));
        RetentionFacts(facts, new(new(length, count, At), SlotAt, Owner, cutoff, priority));
    }
}
