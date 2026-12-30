sealed partial class Proof
{
    // A quantified key can be read before any of the caller's lookups.
    // Give it a stable index based on text, with a separate tag for null.
    // As in TableKey, compare observed strings by content even when two
    // distinct IDs happen to hold the same short literal.
    readonly List<(Val Text, Val Key, Cond Path)> _mapStrings = new();

    Val MapKey(Val key, string type, State st)
    {
        if (WrappedMapKey(type) is { } payload)
            return WrappedKeyIndex(key, type, payload, st);
        if (Primitive(type) != "String")
            return TableKey(key, type, st);
        StringFns();
        Val id = StringIdToStore(key, st.Path);
        Val k = _s.Ite(_s.NonZero(id), _s.Name($"(concat (_ bv1 32) (str_cls {id.Smt}))", 64), Smt.Const(0, 64));
        if (_indices.Count == 0)
        {
            foreach (var prior in _mapStrings)
            {
                Cond path = _s.And(st.Path, prior.Path);
                Cond same = StringsEqual(key, prior.Text, st.Mem, path);
                _s.Defs.Append($"(assert (=> {path.Smt} (= {same.Smt} (= {k.Smt} {prior.Key.Smt}))))\n");
            }
            _mapStrings.Add((key, k, st.Path));
        }
        return k;
    }

    void CheckMapTypes(string[] types)
    {
        CheckTableTypes(types);
        if (SlotOf(types[1]) is { Kind: 's', Number: not NumberKind.Bits })
            throw new Unsupported("map comparison needs integral or string values");
    }

    // Quantify over the whole key domain, including the maximum Int32.
    // Each key is tested only when a binding exists. Count is not a bound
    // on the key or a promise that the keys are dense.
    Cond AllMapKeys(string[] types, State st, Frame f, Func<Val, string, Cond> test, List<Val>? bindings = null)
    {
        var key = SlotOf(types[0]);
        int bits = key.Kind == 't' ? 32 : TableRules.EntryBits(key.Type == "Boolean", key.Bits);
        // A false universal needs a concrete key that counts alongside
        // ordinary lookups. Keep it separate from the arbitrary index used
        // for callback safety checks. For Int64 lift both words of the same
        // instance, starting with the inner (low) word.
        Val Input(Val raw) => key.Kind == 't' ? StringOf(raw) : ReadScalar(_s.Resize(raw, bits, false), key);
        Val witness = _s.Fresh("mapKey" + _mapWitnesses++, Math.Max(bits, 32));
        Val index = MapKey(Input(witness), types[0], st);
        _observedKeys.TryAdd((types[0], index.Smt), index);
        string instance = "";
        Cond Apply(Val raw)
        {
            Val input = Input(raw);
            Val k = MapKey(input, types[0], st);
            _observedKeys.TryAdd((types[0], k.Smt), k);
            Cond result = test(input, k.Smt);
            instance = result.Smt;
            return result;
        }
        Cond EveryWord(string word, Func<Val, Cond> body) =>
            Quantify(ZeroIndex, ZeroIndex, st, f, false, false, (i, _) => body(i),
                allWords: true, lift: (q, lift) => instance = $"(let (({q} {word})) {lift(instance)})");
        Cond all = bits <= 32 ? EveryWord(witness.Smt, Apply)
            : EveryWord($"((_ extract 63 32) {witness.Smt})", high =>
                EveryWord($"((_ extract 31 0) {witness.Smt})", low => Apply(_s.Name($"(concat {high.Smt} {low.Smt})", 64))));
        _s.Defs.Append($"(assert (=> (not {all.Smt}) (not {instance})))\n");
        // Instantiate the universal at the enumerated keys too. For Int64
        // the high and low words must come from the same key.
        if (bindings != null)
            foreach (var raw in bindings)
                _s.Defs.Append($"(assert (=> {all.Smt} (let (({witness.Smt} {raw.Smt})) {instance})))\n");
        return all;
    }

    Cond MapEqual(Val a, Val b, string[] types, State st, Frame f)
    {
        CheckMapTypes(types);
        Cond nil = _s.And(Smt.NullOf(a), Smt.NullOf(b));
        if (a.IsNullLiteral || b.IsNullLiteral) return nil;
        if (a.Table is not { Region: < 0 } left || b.Table is not { Region: < 0 } right)
            throw new Unsupported("unknown immutable map in equality");
        Cond live = _s.And(_s.NonZero(a), _s.NonZero(b));
        if (left.Version == right.Version) return _s.Or(nil, live);
        Cond size = _s.Compare("=", TableCount(left.Version), TableCount(right.Version));
        var slot = SlotOf(types[1]);
        Cond same = AllMapKeys(types, st, f, (_, k) =>
            SameBinding(left.Version, right.Version, k, slot, st.Mem, st.Path));
        return _s.Or(nil, _s.And(live, _s.And(size, same)));
    }

    Cond SameBinding(string a, string b, string key, Slot value,
        System.Collections.Immutable.ImmutableDictionary<int, string> mem, Cond path)
    {
        string x = $"({a} {key})", y = $"({b} {key})";
        Cond p = ContainsEntry(x), q = ContainsEntry(y);
        Val u = ReadTableValue(x, value), v = ReadTableValue(y, value);
        var same = value.Kind == 't' ? StringsEqual(u, v, mem, _s.And(path, _s.And(p, q))) : _s.Compare("=", u, v);
        return _s.Or(_s.And(_s.Not(p), _s.Not(q)), _s.And(_s.And(p, q), same));
    }

    int _mapWitnesses;

    // Every binding counted by a universal predicate needs a distinct
    // key, even when the caller never looks that key up.
    void RequireMapBindings(string version, string type, State st, Frame f, List<Val> bindings)
    {
        var key = SlotOf(type);
        int bits = key.Kind == 't' ? 32 : TableRules.EntryBits(key.Type == "Boolean", key.Bits);
        // For Boolean and byte-sized keys every binding fits in a small
        // sum. Count this version directly, including adds and removals.
        if (bits <= 8)
        {
            Val count = ZeroIndex;
            for (ulong i = 0; i < 1UL << bits; i++)
            {
                // A signed byte is sign-extended on the IL stack before
                // the table normalizes it. Use the same key as the lookup.
                Val index = MapKey(ReadScalar(Smt.Const(i, bits), key), type, st);
                Cond bound = ContainsEntry($"({version} {index.Smt})");
                count = _s.Binary("bvadd", count, _s.FromCond(bound));
                _s.ArrayIndices.Add(Smt.Const(i, 32).Smt);
            }
            _s.Defs.Append($"(assert (=> {st.Path.Smt} (= {TableCount(version).Smt} {count.Smt})))\n");
            return;
        }
        // Give each ordinal below Count a present key. A left inverse on
        // normalized keys makes the enumeration injective without a second
        // quantifier or any assumption about the order of the keys.
        int id = _mapWitnesses++;
        _s.Defs.Append($"(declare-fun keyAt{id} ((_ BitVec 32)) (_ BitVec {bits}))\n");
        _s.Defs.Append($"(declare-fun ordinal{id} ((_ BitVec 64)) (_ BitVec 32))\n");
        Cond Binding(Val i, bool instance)
        {
            Val raw = _s.Name($"(keyAt{id} {i.Smt})", bits);
            Val k = MapKey(key.Kind == 't' ? StringOf(raw) : ReadScalar(raw, key), type, st);
            if (instance)
            {
                _observedKeys.TryAdd((type, k.Smt), k);
                bindings.Add(_s.Resize(raw, Math.Max(bits, 32), false));
            }
            Cond present = ContainsEntry($"({version} {k.Smt})");
            Cond binding = _s.And(present, _s.Name($"(= (ordinal{id} {k.Smt}) {i.Smt})"));
            if (instance || key.Kind != 't') return binding;

            // MapKey compares the concrete prefix by content. A quantified
            // key also has to differ in text from every earlier key, even
            // when the solver assigns the two strings different class IDs.
            Cond distinct = Quantify(ZeroIndex, i, st, f, false, false, (j, _) =>
            {
                Val earlier = _s.Name($"(keyAt{id} {j.Smt})", 32);
                return _s.Not(StringsEqual(StringOf(raw), StringOf(earlier), st.Mem, st.Path));
            });
            return _s.And(binding, distinct);
        }
        // Instantiate small counts directly. Keep the same inverse for
        // the quantified tail so no later key can duplicate these keys.
        const uint prefix = 3;
        Val size = TableCount(version);
        for (uint i = 0; i < prefix; i++)
        {
            Val ordinal = Smt.Const(i, 32);
            Cond active = _s.And(st.Path, _s.Compare("bvult", ordinal, size));
            Cond binding = Binding(ordinal, true);
            _s.Defs.Append($"(assert (=> {active.Smt} {binding.Smt}))\n");
        }
        Val start = Smt.Const(prefix, 32);
        Cond tail = Quantify(start, size, st, f, false, false, (i, _) => Binding(i, false));
        Cond more = _s.And(st.Path, _s.Compare("bvult", start, size));
        _s.Defs.Append($"(assert (=> {more.Smt} {tail.Smt}))\n");
    }

    Cond MapForAll(string version, string[] types, Val fn, State st, Frame f, int pc)
    {
        CheckMapTypes(types);
        var predicate = OptimizedFolder(fn, types[0], types[1], "Boolean")
            ?? throw new Unsupported("Map.forall needs a two-argument predicate");
        RequireReadOnlyPredicate(predicate.Fn, "Map.forall predicate writes memory");
        List<Val> bindings = [];
        RequireMapBindings(version, types[0], st, f, bindings);
        var entry = f.Pass is { After: true } ? f.Pass.Entry : f.LambdaEntry;
        var slot = SlotOf(types[1]);
        return AllMapKeys(types, st, f, (key, k) =>
        {
            string binding = $"({version} {k})";
            Cond present = ContainsEntry(binding);
            var args = DelegateArgs(predicate, key, ReadTableValue(binding, slot));
            int identities = _stringIdentityTests;
            Cond holds = PredicateResult(Run(predicate.Fn, args, [], present, st.Mem,
                lambdaEntry: entry, checks: f.ChecksAt(pc)));
            if (_stringIdentityTests != identities)
                throw new Unsupported("string reference identity in Map.forall");
            return _s.Or(_s.Not(present), holds);
        }, bindings);
    }
}
