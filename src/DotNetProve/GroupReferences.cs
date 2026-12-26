sealed partial class Proof
{
    const string SameReferencesInGroups = "Prove::SameReferencesInGroups(" + ListType + "<!!0>,"
        + ListType + "<" + ListType + "<!!0>>)Boolean`1";

    // An abstract return carries no guarantee by itself. Reuse the same
    // predicate only for the identical immutable source and rows, so that
    // a checked Ensures can establish it on the caller's current path.
    readonly List<(ListV Source, ListV Rows, Cond Same)> _partitions = [];

    Cond ReferencePartition(State st, Val input, Val result)
    {
        Cond valid = _s.Not(_s.Or(Smt.NullOf(input), Smt.NullOf(result)));
        if (valid.K == false) return Cond.False;
        ListV source = Indexed(input.List), rows = Indexed(result.List);
        if (ReferenceEquals(source, rows.GroupSource)) return valid;
        if (rows.ContractRows)
        {
            RequireExactWitness("grouped reference counts");
            foreach (var p in _partitions)
                if (ReferenceEquals(source, p.Source) && ReferenceEquals(rows, p.Rows))
                    return _s.And(valid, p.Same);
            var same = _s.FreshBool($"partition{_partitions.Count}");
            _partitions.Add((source, rows, same));
            return _s.And(valid, same);
        }

        // For small lists count occurrences, including repeated aliases
        // and nulls. Equal totals rule out extras outside the source.
        var expected = Members(source).ToList();
        var actual = new List<ListEntry>();
        foreach (var (row, present) in Members(rows))
        {
            Cond nil = Smt.NullOf(row);
            valid = _s.And(valid, _s.Not(_s.And(present, nil)));
            if (nil.K == true) continue;
            foreach (var (item, included) in Members(Indexed(row.List)))
                actual.Add(new(item, _s.And(present, included)));
        }
        valid = _s.And(valid, _s.Compare("=", Count(expected), Count(actual)));
        foreach (var (item, present) in expected)
        {
            var same = _s.Compare("=", Count(expected, item), Count(actual, item));
            valid = _s.And(valid, _s.Or(_s.Not(present), same));
        }
        return valid;

        IEnumerable<ListEntry> Members(ListV list)
        {
            if (list.Entries is { Count: <= ExactItems } entries)
            {
                foreach (var entry in entries) yield return entry;
                yield break;
            }
            if (!ShortReduction(st, list.Length))
                throw new Unsupported($"comparing grouped references needs a partition or at most {ExactItems} entries per list");
            for (ulong i = 0; i < ExactItems; i++)
            {
                Val index = Smt.Const(i, 32);
                Cond present = _s.Compare("bvult", index, list.Length);
                if (present.K == false || present.K == null && Answer(_s.And(st.Path, present), 150) == "unsat") break;
                yield return new(list.At(index), present);
            }
        }

        Val Count(List<ListEntry> entries, Val? target = null)
        {
            Val count = ZeroIndex;
            foreach (var (item, present) in entries)
            {
                var include = present;
                if (target != null)
                {
                    if (MayBeSingleton(item, target) || MayBeSingleton(target, item))
                        throw new Unsupported("possible static singleton in a group");
                    include = _s.And(include, _s.Compare("=", Id(item), Id(target)));
                }
                count = _s.Binary("bvadd", count, _s.FromCond(include));
            }
            return count;
        }

        Val Id(Val item) => ObjectId(item) ?? throw new Unsupported("unknown grouped reference");
    }
}
