// The Keys of a dictionary as a list in some order. Each key is there once,
// and a key is in the list exactly when the dictionary has it. The list
// stands for the dictionary as it was when the program asked for Keys.
sealed partial class Proof
{
    sealed record KeyList(int Table, string Version, string Type, Val Keys, string Items, string Place, int Bytes);

    readonly Dictionary<(int Table, string Version), KeyList> _keyLists = [];
    readonly Dictionary<int, KeyList> _keyViews = [];

    Val KeysOf(State st, Frame f, TableRef table, string version, string type)
    {
        if (!_keyLists.TryGetValue((table.Region, version), out var list))
        {
            if (_indices.Count != 0) throw new Unsupported("the keys of a dictionary inside a quantified predicate");
            bool text = Primitive(type) == "String";
            string listType = ListPrefix + type + ">";
            if (!text && ListElem(listType) == null) throw new Unsupported("the keys of a dictionary of " + TypeShort(type));
            int bytes = text ? StringIdBytes : SharedOf(type) != null ? AddressBytes : ListElementBytes(SlotOf(type)), id = _keyLists.Count, region = _regions.Count;
            _regions.Add(text ? new("the keys of a dictionary", Smt.Const(4 + StringIdBytes * MaxArrayLength, 64), Logical: true)
                : new("the keys of a dictionary", Smt.Const((ulong)LayoutOf(listType).Size, 64), IsObject: true, Logical: true, Fields: LayoutOf(listType)));
            string items = $"keys{id}", place = $"keyPlace{id}";
            _s.Defs.Append($"(declare-fun {items} ((_ BitVec 32)) (_ BitVec {8 * bytes}))\n(declare-fun {place} ((_ BitVec 64)) (_ BitVec 32))\n");
            string memory = ItemMemory(ZeroMem(), text ? 4 : (int)ListHeader(region), bytes, items);
            _poolMem[region] = memory;
            var empty = System.Collections.Immutable.ImmutableDictionary<int, string>.Empty.SetItem(region, memory);
            string filled = StoreMem(empty, region, Smt.Const(0, 64), _s.Resize(TableCount(version), 32, false), 4)[region];
            _listItems[(filled, bytes)] = items;
            _poolMem[region] = filled;
            Val keys = text ? new("strings", 0, null) { Strings = new(region, null) } : new("object", 0, null, Ref: new(region, Smt.Const(0, 64)));
            list = new(table.Region, version, type, keys, items, place, bytes);
            _keyLists.Add((table.Region, version), list);
            _keyViews.Add(region, list);
            _standardLists.Add(region, new(type, Cond.True, Cond.True, false, Cond.True, false) { View = true });
            // Text is only compared for the keys that a path reads.
            if (!text)
                _keyFacts[list] = Quantify(ZeroIndex, _s.Resize(TableCount(version), 32, false), st, f, false, false, (i, _) =>
                {
                    _predicateIndices.Add(i.Smt);
                    return KeyAt(list, i, st);
                });
            foreach (var key in _observedKeys.Where(k => k.Key.Type == type).Select(k => k.Value).ToList()) FindKey(st, list, key);
        }
        if (_keyFacts.TryGetValue(list, out var facts)) st.Path = _s.And(st.Path, facts);
        return list.Keys;
    }

    readonly Dictionary<KeyList, Cond> _keyFacts = [];

    Cond KeyAt(KeyList list, Val index, State st)
    {
        Val raw = _s.Name($"({list.Items} {index.Smt})", 8 * list.Bytes);
        Val k = SharedOf(list.Type) is { } shared ? SharedElement(shared, raw).Ref!.Offset
            : TableKey(Primitive(list.Type) == "String" ? StringOf(raw) : ReadScalar(raw, SlotOf(list.Type)), list.Type, st);
        if (_indices.Count == 0) _observedKeys.TryAdd((list.Type, k.Smt), k);
        // No dictionary has a null key.
        Cond real = SharedOf(list.Type) == null && Primitive(list.Type) != "String" ? Cond.True : _s.NonZero(Primitive(list.Type) == "String" ? raw : k);
        return _s.And(_s.And(real, ContainsEntry($"({list.Version} {k.Smt})")), _s.Name($"(= ({list.Place} {k.Smt}) {index.Smt})"));
    }

    // The path reads this key, so the dictionary has it.
    void UseKey(State st, int region, Val index)
    {
        if (_indices.Count != 0 || !_keyViews.TryGetValue(region, out var list)) return;
        Cond inside = _s.Compare("bvult", index, _s.Resize(TableCount(list.Version), 32, false));
        st.Path = _s.And(st.Path, _s.Or(_s.Not(inside), KeyAt(list, index, st)));
    }

    // And a key that the dictionary has is somewhere in the list.
    void FindKey(State st, KeyList list, Val key)
    {
        Val place = _s.Name($"({list.Place} {key.Smt})", 32), raw = _s.Name($"({list.Items} {place.Smt})", 8 * list.Bytes);
        if (Primitive(list.Type) == "String") return;
        Val k = SharedOf(list.Type) is { } shared ? SharedElement(shared, raw).Ref!.Offset : TableKey(ReadScalar(raw, SlotOf(list.Type)), list.Type, st);
        _s.ArrayIndices.Add(place.Smt);
        _s.NoteAccess(place.Smt);
        Cond listed = _s.And(_s.Compare("bvult", place, _s.Resize(TableCount(list.Version), 32, false)), _s.Compare("=", k, key));
        st.Path = _s.And(st.Path, _s.Or(_s.Not(ContainsEntry($"({list.Version} {key.Smt})")), listed));
    }

    void RequireCurrentKeys(State st, int region)
    {
        if (_keyViews.TryGetValue(region, out var list) && MemoryVersion(st.Mem, list.Table) != list.Version)
            throw new Unsupported("reading the keys of a dictionary that may have changed");
    }
}
