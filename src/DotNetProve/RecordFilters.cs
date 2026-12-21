// A source index can be read before or after filtering. Share the same
// observations so both orders constrain the selection at filter time.
sealed class RecordReads(string type)
{
    public string Type => type;
    readonly Dictionary<(string, string), (Val Index, Val Record, Cond Present)> _seen = new();
    event Action<Val, Val, Cond>? Read;

    public void Observe(Val index, Val record, Cond? present = null)
    {
        present ??= Cond.True;
        if (present.K != false && _seen.TryAdd((index.Smt, present.Smt), (index, record, present)))
            Read?.Invoke(index, record, present);
    }

    public void Subscribe(Action<Val, Val, Cond> observer)
    {
        foreach (var (index, record, present) in _seen.Values) observer(index, record, present);
        Read += observer;
    }
}

sealed partial class Proof
{
    int _recordFilters;

    Val? FilterRecords(Val fn, string type, ListV source, State st)
    {
        if (source.Records is not { } reads || reads.Type != type ||
            RecordTest(FunctionTarget(fn, [type, "Boolean"]), type, st.Mem, [fn], null, out bool readsRecord) is not { } test) return null;

        // A uniform predicate never dereferences its argument, so no
        // region is needed and the length is exact even without reads.
        if (!readsRecord)
            return ListValue(new(_s.Ite(test(NullLiteral), source.Length, ZeroIndex), source.At) { Records = reads });

        RequireExactWitness("List.filter over records");
        // rank(p) counts retained entries in [0,p). Instantiate the prefix
        // laws at observed indices only. Between observations the count can
        // grow by any amount from zero to the size of the gap.
        string name = $"recordFilter{_recordFilters++}";
        _s.Defs.Append($"(declare-fun {name}_rank ((_ BitVec 32)) (_ BitVec 32))\n" +
            $"(declare-fun {name}_index ((_ BitVec 32)) (_ BitVec 32))\n");
        var path = st.Path;
        void Assume(string fact) => _s.Defs.Append($"(assert (=> {path.Smt} {fact}))\n");
        var prefixes = new Dictionary<string, Val>();
        Val Rank(Val p)
        {
            if (prefixes.TryGetValue(p.Smt, out var known)) return known;
            var rank = _s.Name($"({name}_rank {p.Smt})", 32);
            Assume($"(bvule {rank.Smt} {p.Smt})");
            foreach (var (q, earlier) in prefixes)
            {
                // Both the retained count and the discarded count are monotone.
                static string Ordered(string a, string b, string x, string y) =>
                    $"(=> (bvule {a} {b}) (and (bvule {x} {y}) (bvule (bvsub {y} {x}) (bvsub {b} {a}))))";
                Assume(Ordered(q, p.Smt, earlier.Smt, rank.Smt));
                Assume(Ordered(p.Smt, q, rank.Smt, earlier.Smt));
            }
            return prefixes[p.Smt] = rank;
        }

        Rank(ZeroIndex);
        var length = Rank(source.Length);
        var resultReads = new RecordReads(type);
        void Observe(Val i, Val item, Cond present)
        {
            var before = Rank(i);
            var after = Rank(_s.Binary("bvadd", i, OneIndex));
            var keep = test(item);
            var next = _s.Binary("bvadd", before, _s.FromCond(keep));
            var valid = _s.And(present, _s.Compare("bvult", i, source.Length));
            Assume($"(=> {valid.Smt} (= {after.Smt} {next.Smt}))");
            // A later filter can use this match even if no one indexed the
            // intermediate list. Rejected entries do not occupy their rank.
            resultReads.Observe(before, item, _s.And(path, _s.And(valid, keep)));
        }
        reads.Subscribe(Observe);

        var selected = new Dictionary<string, Val>();
        Val At(Val j)
        {
            if (selected.TryGetValue(j.Smt, out var known)) return known;
            var i = _s.Name($"({name}_index {j.Smt})", 32);
            var item = source.At(i);
            var keep = test(item);
            Assume($"(=> (bvult {j.Smt} {length.Smt}) (and (bvult {i.Smt} {source.Length.Smt}) " +
                $"(= {Rank(i).Smt} {j.Smt}) {keep.Smt}))");
            return selected[j.Smt] = item;
        }
        // Even a test of IsEmpty needs a matching source position if
        // the result is nonempty. This also ties it to List.exists.
        At(ZeroIndex);
        return ListValue(new(length, At) { Records = resultReads });
    }
}
