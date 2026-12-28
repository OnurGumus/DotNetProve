sealed partial class Proof
{
    const string PairPriority = "System.ValueTuple`2<Int32,Int32>";

    // A packed tuple has Item1 in its low word. Swap the words and
    // flip each sign bit so unsigned comparisons implement the default
    // lexicographic order on signed fields. This is its own inverse.
    Val PairKey(Val tuple)
    {
        if (tuple.Width != 64) throw new Unsupported("a malformed pair priority");
        return _s.Name($"(bvxor (concat ((_ extract 31 0) {tuple.Smt}) ((_ extract 63 32) {tuple.Smt})) #x8000000080000000)", 64);
    }

    Slot PrioritySlot(string type) => SlotOf(type == PairPriority ? "UInt64" : type);

    readonly List<(string Choice, string Unique)> _priorityReads = new();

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
        _priorityPositions.Add(position.Smt);
        _priorityPredicates.Add(minimal.Smt);
        st.Path = _s.And(st.Path, _s.Or(_s.Not(present), _s.And(valid, minimal)));
        return winner with { Live = present };
    }
}
