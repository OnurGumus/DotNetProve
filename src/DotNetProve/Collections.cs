using System.Collections.Immutable;

// Immutable maps and sets carry their version directly. A mutable table's
// aliases all consult the same region in the current path's memory.
sealed record TableRef(string Version, int Region = -1, string? HashSetKey = null, Val? Descriptor = null);

sealed partial class Proof
{
    const string DictionaryType = "System.Collections.Generic.Dictionary`2";
    const string HashSetType = "System.Collections.Generic.HashSet`1";
    const string MapType = "Microsoft.FSharp.Collections.FSharpMap`2";
    const string SetType = "Microsoft.FSharp.Collections.FSharpSet`1";
    const string MapModule = "Microsoft.FSharp.Collections.MapModule";
    const string SetModule = "Microsoft.FSharp.Collections.SetModule";
    const string ListType = "Microsoft.FSharp.Collections.FSharpList`1";
    const string OptionType = "Microsoft.FSharp.Core.FSharpOption`1";

    static bool MutableTable(string type) => type.StartsWith(DictionaryType + "<", StringComparison.Ordinal)
        || type.StartsWith(HashSetType + "<", StringComparison.Ordinal);
    static bool IsTable(string type) => MutableTable(type) || type.StartsWith(MapType + "<", StringComparison.Ordinal)
        || type.StartsWith(SetType + "<", StringComparison.Ordinal) || IsImmutableTable(type);

    // One function per version. Bit 64 signals presence, independent of
    // the payload (including a stored zero). A write shadows just one key.
    const string TableSort = "(_ BitVec 65)";
    const string Absent = "(_ bv0 65)";
    readonly Dictionary<string, Val> _tableCounts = new();
    readonly HashSet<int> _tableRegions = new();
    readonly HashSet<int> _numericDictionaries = new();
    // What to put in place of contents that a call or loop may change.
    readonly Dictionary<int, Func<string>> _unknownTables = new();
    readonly Dictionary<string, (string Name, string Version, string KeyType, string? ValueType)> _tableInputs = new();
    readonly Dictionary<(string Type, string Key), Val> _observedKeys = new();

    string TableVersion(Val count, string body)
    {
        string name = "table" + _tableCounts.Count;
        _tableCounts.Add(name, count);
        _s.Defs.Append($"(define-fun {name} ((k (_ BitVec 64))) {TableSort} {body})\n");
        return name;
    }

    Val TableCount(string version) => _tableCounts.TryGetValue(version, out var count) ? count
        : throw new Unsupported("a mutable collection after a call or loop that may change it");

    string JoinTables(Cond c, string a, string b)
    {
        if (a == b || c.K == true) return a;
        if (c.K == false) return b;
        if (_ordinalTrial && _sliceRows.TryGetValue(a, out var first) && _sliceRows.TryGetValue(b, out var second))
            return JoinSampleRows(c, first, second);
        if (_queues.ContainsKey(a) || _queues.ContainsKey(b)) return JoinQueues(c, a, b);
        Val x = TableCount(a), y = TableCount(b);
        int width = Math.Max(x.Width, y.Width);
        Val count = _s.Ite(c, _s.Resize(x, width, false), _s.Resize(y, width, false));
        var version = TableVersion(count, $"(ite {c.Smt} ({a} k) ({b} k))");
        if (_setRemainders.ContainsKey(a) || _setRemainders.ContainsKey(b))
            _setRemainders[version] = mask => _s.Or(_s.And(c, Remainder(a, mask)), _s.And(_s.Not(c), Remainder(b, mask)));
        return version;
    }

    Val JoinCollections(Cond c, Val a, Val b)
    {
        Cond nil = _s.Or(_s.And(c, Smt.NullOf(a)), _s.And(_s.Not(c), Smt.NullOf(b)));
        if (a.IsNullLiteral || b.IsNullLiteral)
            return (a.IsNullLiteral ? b : a) with { Null = nil };
        if (a is { Smt: "pair", Items: { } left } && b is { Smt: "pair", Items: { } right })
        {
            if (left.Count() != right.Count()) throw new Unsupported("tuples of different sizes meet");
            var items = TupleItems(left.Zip(right, (x, y) => _s.Ite(c, x, y)));
            return a with { Items = items, Null = nil };
        }
        if (a.List != null && b.List != null)
            return JoinLists(c, a.List, b.List) with { Null = nil };
        if (a.Case != null && b.Case != null)
            return JoinCases(c, a.Case, b.Case);
        if (a.Choice != null && b.Choice != null)
            return JoinChoices(c, a.Choice, b.Choice) with { Null = nil };
        if (a.Option is { } x && b.Option is { } y)
            return a with { Option = new(_s.Ite(c, x.Id, y.Id), _s.Ite(c, x.Payload, y.Payload)), Null = nil };
        if (a.Table != null && b.Table != null)
        {
            if (a.Table == b.Table) return a with { Null = nil };
            if (a.Table.Region < 0 && b.Table.Region < 0)
            {
                Val? descriptor = a.Table.Descriptor is { } first && b.Table.Descriptor is { } second
                    ? _s.Ite(c, first, second) : null;
                return a with { Table = new(JoinTables(c, a.Table.Version, b.Table.Version), Descriptor: descriptor), Null = nil };
            }
        }
        throw new Unsupported("different mutable collection references meet");
    }

    Val MakeTable(string version, bool mutable, ref ImmutableDictionary<int, string> mem,
        string? hashSetKey = null, bool exact = false, bool numericDictionary = false, bool plainValues = false)
    {
        int region = -1;
        if (mutable)
        {
            region = _regions.Count;
            // One logical byte for the whole table in Prove.Modifies. No
            // array segment can grant permission to mutate this region.
            _regions.Add(new("collection", Smt.Const(1, 64), Logical: true, Exact: exact));
            _tableRegions.Add(region);
            if (numericDictionary) _numericDictionaries.Add(region);
            if (plainValues) _unknownTables[region] = LoopDictionary;
            mem = mem.SetItem(region, version);
        }
        if (region >= 0 && hashSetKey != null)
            _unknownTables[region] = () =>
            {
                string unknown = LoopDictionary();
                RegisterSetInput(hashSetKey, unknown);
                return unknown;
            };
        return new Val("collection", 0, null) { Table = new(version, region, hashSetKey) };
    }

    // Empty implies no key. For other sizes the unknown entries
    // overapproximate the possible contents of an input or loop table.
    string UnknownTable(Val count, string[]? mapTypes = null, bool required = false, bool sharedKeys = false, SharedClass? value = null)
    {
        string entries = "entries" + _tableCounts.Count;
        _s.Defs.Append($"(declare-fun {entries} ((_ BitVec 64)) {TableSort})\n");
        string entry = $"({entries} k)";
        if (mapTypes != null) entry = InitialMapEntry(entry, mapTypes, required);
        // An input holds only objects that were there on entry.
        if (value != null)
        {
            entry = $"(bvand {entry} (_ bv{(System.Numerics.BigInteger.One << 64) + NewObjects - (ulong)value.Stride} 65))";
            if (required) entry = $"(bvor {entry} (_ bv{value.Stride} 65))";
        }
        if (sharedKeys) entry = $"(ite (bvult k (_ bv{NewObjects} 64)) {entry} {Absent})";
        return TableVersion(count, $"(ite (= {count.Smt} (_ bv0 32)) {Absent} {entry})");
    }

    // One fresh map per region, so aliases see the same arbitrary loop
    // state. Count is a nonnegative Int32, independent of the entry count.
    string LoopDictionary() =>
        UnknownTable(_s.Resize(_s.Fresh("loop_count" + _tableCounts.Count, 31), 32, false));

    // These operations cannot invoke user comparison code when all keys
    // and payloads are built-in values. A predicate passed to ForAll can.
    bool PureMapOperation(Callee call)
    {
        if (!FSharpMember(call)) return false;
        static bool Simple(string t) => PrimitiveRules.Integral(t) || t == "String";
        if (call.MethodArgs is [var t] && GenericComparison(call) == "=")
            return OpenName(t) is OptionType or MapType && FunctionalTypes(t).All(Simple);
        if (Short(call.Key) == OptionType + "::Some") return true;
        var key = Short(call.Key);
        if (key is not (MapModule + "::Add" or MapModule + "::Remove" or MapModule + "::TryFind"
            or MapModule + "::ContainsKey" or MapModule + "::Find" or MapModule + "::Count"
            or MapType + "::Add" or MapType + "::Remove" or MapType + "::TryFind"
            or MapType + "::ContainsKey" or MapType + "::get_Item" or MapType + "::get_Count")) return false;
        return (call.HasThis ? call.TypeArgs : call.MethodArgs) is [var k, var v] && Simple(k) && Simple(v);
    }

    bool DictionaryRead(Callee callee)
    {
        // TryGetValue writes its out argument. Only ordinary reads may
        // occur in invariants and quantified predicates.
        if (!callee.HasThis || callee.Key is not (DictionaryType + "::ContainsKey(!0)Boolean"
            or DictionaryType + "::get_Item(!0)!1" or DictionaryType + "::get_Count()Int32") && !DictionaryViewRead(callee.Key)) return false;
        RequireFrameworkMember(callee);
        return true;
    }

    Val InputTable(string type, string name, Cond? nil, ref ImmutableDictionary<int, string> mem, bool requiredValue)
    {
        var types = World.SplitArgs(type[(type.IndexOf('<') + 1)..^1]);
        CheckTableTypes(types, OpenName(type) == MapType);
        Val count = _s.Fresh("table_count" + _tableInputs.Count, 32);
        _inputs.Add((count.Smt, ScalarSlot("Int32"), 32));
        _s.Defs.Append($"(assert (bvsge {count.Smt} (_ bv0 32)))\n");
        string version = UnknownTable(count, OpenName(type) == MapType ? types : null, requiredValue,
            SharedOf(types[0]) != null, types.Length == 2 ? SharedOf(types[1]) : null);
        _tableInputs.Add(count.Smt, (name, version, types[0], types.Length == 2 ? types[1] : null));
        if (requiredValue && types.Length == 2 && SharedOf(types[1]) != null) _presentTables.Add(version);
        if (OpenName(type) == MapType) _mapSources[version] = new(version);
        bool hashSet = type.StartsWith(HashSetType + "<", StringComparison.Ordinal);
        if (hashSet || type.StartsWith(SetType + "<", StringComparison.Ordinal) || OpenName(type) == ImmutableSetType)
            RegisterSetInput(types[0], version);
        return MakeTable(version, MutableTable(type), ref mem, hashSet ? types[0] : null,
            numericDictionary: MutableTable(type) && !hashSet && types.All(t => Primitive(t) != "String"),
            plainValues: MutableTable(type) && !hashSet && Primitive(types[1]) != "String") with { Null = nil };
    }

    // Each distinct observed key present on entry accounts for one item.
    // Ask about the original functions even for lookups after add/remove.
    // An unobserved key may account for the rest of the count.
    void ConstrainTableCounts()
    {
        var inputs = _tableInputs.Values.Select(t => (t.Version, t.KeyType)).Concat(_loopTables)
            .Concat(_initialMaps.Select(m => (Version: m.Value, KeyType: FunctionalTypes(m.Key.Type)[0])))
            .ToLookup(t => t.KeyType, t => t.Version);
        foreach (string key in inputs.Select(g => g.Key).Union(_setDomains.Keys))
        {
            var keys = _observedKeys.Where(k => k.Key.Type == key).Select(k => k.Value).ToArray();
            Slot slot = SlotOf(key);
            int bits = TableRules.EntryBits(slot.Type == "Boolean", slot.Bits);
            int limit = TableRules.CountLimit(slot.Kind == 's', slot.Type == "Boolean", slot.Bits);
            // Only a key-space bound can be reduced by missing keys. The
            // signed count limit still permits other, unobserved keys.
            Val? keyLimit = limit < int.MaxValue ? Smt.Const((ulong)limit, 32) : null;
            _setDomains.TryGetValue(key, out var sets);
            if (sets?.Results.Count == 0) sets = null;
            if (sets == null && keyLimit == null && keys.Length < 2) continue;
            var first = new Cond[keys.Length];
            for (int i = 0; i < keys.Length; i++)
            {
                first[i] = Cond.True;
                for (int j = 0; j < i; j++)
                    first[i] = _s.And(first[i], _s.Not(_s.Compare("=", keys[i], keys[j])));
            }
            if (sets != null) ConstrainSetSizes(sets, keys, first, slot.Kind == 's' ? bits : 64);
            foreach (string version in inputs[key])
            {
                if (sets?.Inputs.Contains(version) == true) continue;
                Val count = TableCount(version);
                Val seen = Smt.Const(0, 32);
                Val? available = keyLimit;
                for (int i = 0; i < keys.Length; i++)
                {
                    Cond present = ContainsEntry($"({version} {keys[i].Smt})");
                    seen = _s.Binary("bvadd", seen, _s.FromCond(_s.And(first[i], present)));
                    if (available != null)
                        available = _s.Binary("bvsub", available, _s.FromCond(_s.And(first[i], _s.Not(present))));
                }
                _s.Defs.Append($"(assert (bvule {seen.Smt} {count.Smt}))\n");
                if (available != null)
                    _s.Defs.Append($"(assert (bvule {count.Smt} {available.Smt}))\n");
            }
        }
    }

    void CheckTableTypes(string[] types, bool immutableMap = false)
    {
        for (int i = 0; i < types.Length; i++)
        {
            if (Primitive(types[i]) == "String") continue;
            if (!immutableMap) NeedSharedList(types[i]);
            if (!immutableMap && SharedOf(types[i]) != null && (i == 1 || ReferenceEquality(types[i]))) continue;
            if (immutableMap && (WrappedMapKey(types[i]) != null || i == 1 && MapRecord(types[i]))) continue;
            Slot slot = SlotOf(types[i]);
            if (!TableRules.SupportedSlot(slot.Kind == 's', IsStruct(slot), slot.Bits, types[i].EndsWith('*'),
                i == 0, slot.Number == NumberKind.Bits))
                throw new Unsupported("collection " + (i == 0 ? "key" : "value") + " of type " + types[i]);
        }
    }

    bool TableConstructor(Callee callee, State st, Frame f, int pc)
    {
        string member = Short(callee.Key);
        if (TupleConstructor(callee))
        {
            RequireFrameworkMember(callee);
            int count = callee.Sig.ParameterTypes.Length;
            var items = TupleItems(st.Stack.TakeLast(count));
            st.Stack.RemoveRange(st.Stack.Count - count, count);
            st.Stack.Add(new Val("pair", 0, null) { Items = items });
            return true;
        }
        if (member is SetType + "::.ctor" or MapType + "::.ctor" && callee.Sig.ParameterTypes.Length == 1)
        {
            TableOfList(callee.TypeArgs.Select(t => Subst(t, f.TypeArgs)).ToArray(), st);
            return true;
        }
        if (member is not (DictionaryType + "::.ctor" or HashSetType + "::.ctor")) return false;
        RequireFrameworkMember(callee);
        var types = callee.TypeArgs.Select(t => Subst(t, f.TypeArgs)).ToArray();
        CheckTableTypes(types);
        if (member == HashSetType + "::.ctor" && callee.Sig.ParameterTypes is ["System.Collections.Generic.IEnumerable`1<!0>"])
        {
            Val source = PopNumber(st);
            NumericGuard(st, _s.Not(Smt.NullOf(source)), "passes null to a HashSet operation", f, pc);
            if (st.Path.K != false)
            {
                var version = HashSetSource(st, f, pc, types[0], source);
                st.Stack.Add(MakeTable(version, true, ref st.Mem, types[0], exact: true));
            }
            return true;
        }
        if (callee.Sig.ParameterTypes is ["Int32"])
        {
            Val capacity = PopNumber(st);
            NumericGuard(st, _s.Compare("bvsge", capacity, Smt.Const(0, 32)), "negative collection capacity", f, pc);
        }
        else if (callee.Sig.ParameterTypes.Length != 0)
            throw new Unsupported("a collection constructor with a comparer or source");
        st.Stack.Add(MakeTable(TableVersion(Smt.Const(0, 32), Absent), true, ref st.Mem,
            member == HashSetType + "::.ctor" ? types[0] : null, exact: true,
            numericDictionary: member == DictionaryType + "::.ctor" && types.All(t => Primitive(t) != "String"),
            plainValues: member == DictionaryType + "::.ctor" && Primitive(types[1]) != "String"));
        return true;
    }

    // String keys are compared by content. Reuse an earlier key's number
    // only on paths on which that key was actually observed.
    readonly List<(Val Text, Val Id, Cond Path)> _tableStrings = new();

    Val TableKey(Val key, string type, State st)
    {
        if (SharedOf(type) is { } shared) return SharedAddress(shared, key);
        if (Primitive(type) != "String")
            return _s.Resize(StoreTo(key, SlotOf(type)), 64, false);
        Val id = Smt.Const((ulong)_tableStrings.Count, 64);
        foreach (var prior in _tableStrings)
        {
            Cond same = StringsEqual(key, prior.Text, st.Mem, _s.And(st.Path, prior.Path));
            id = _s.Ite(_s.And(prior.Path, same), prior.Id, id);
        }
        _tableStrings.Add((key, id, st.Path));
        return id;
    }

    Val TableValue(Val value, Slot slot, State st) => slot.Kind switch
    {
        'r' when SharedOf(slot.Type) is { } shared => SharedAddress(shared, value),
        't' => StringIdToStore(value, st.Path),
        'r' => ObjectId(value) ?? throw new Unsupported("a map value without record identity"),
        _ => StoreTo(value, slot)
    };

    Val ReadTableValue(string entry, Slot slot)
    {
        if (slot.Kind == 'r' && SharedOf(slot.Type) is { } shared)
            return SharedElement(shared, _s.Name($"((_ extract 63 0) {entry})", 64));
        if (slot.Kind == 'r')
        {
            var id = _s.Name($"((_ extract 31 0) {entry})", 32);
            return RecordAt(id, slot.RequireType(), "map " + entry, Cond.False, required: false);
        }
        if (slot.Kind == 't') return StringOf(_s.Name($"((_ extract 31 0) {entry})", 32));
        int bits = TableRules.EntryBits(slot.Type == "Boolean", slot.Bits);
        return ReadScalar(_s.Name($"((_ extract {bits - 1} 0) {entry})", bits), slot);
    }

    Cond ContainsEntry(string entry) => _s.Name($"(= ((_ extract 64 64) {entry}) #b1)");

    string ChangeTable(string version, Val k, Cond found, Val? value, bool tryAdd = false)
    {
        Val count = TableCount(version);
        string updated = Absent;
        if (value != null)
        {
            updated = $"(concat #b1 {_s.Resize(value, 64, false).Smt})";
            if (tryAdd) updated = $"(ite {found.Smt} ({version} {k.Smt}) {updated})";
        }
        Val delta = _s.Resize(_s.FromCond(value == null ? found : _s.Not(found)), count.Width, false);
        Val nextCount = _s.Binary(value == null ? "bvsub" : "bvadd", count, delta);
        var next = TableVersion(nextCount, $"(ite (= k {k.Smt}) {updated} ({version} k))");
        if (_mapSources.TryGetValue(version, out var source)) _mapSources[next] = source;
        if (_setRemainders.TryGetValue(version, out var remainder)) _setRemainders[next] = remainder;
        return next;
    }

    // F# emits a list of Tuple<K,V> for Map.ofList and may inline
    // Set.ofList to the FSharpSet constructor. Process in source order.
    void TableOfList(string[] types, State st)
    {
        CheckTableTypes(types, types.Length == 2);
        var list = st.Stack[^1];
        if (list.Smt != "list" || list.Items == null || _indices.Count > 0)
            throw new Unsupported("a collection source other than an F# list literal");
        string version = TableVersion(Smt.Const(0, 32), Absent);
        foreach (Val item in list.Items)
        {
            bool map = types.Length == 2;
            if (map && (item.Smt != "pair" || item.Items == null || Smt.NullOf(item).K != false))
                throw new Unsupported("a map entry other than a non-null pair");
            Val k = map ? MapKey(item.Items!.Peek(), types[0], st) : TableKey(item, types[0], st);
            _observedKeys.TryAdd((types[0], k.Smt), k);
            Val value = map ? TableValue(item.Items!.Pop().Peek(), SlotOf(types[1]), st) : Smt.Const(0, 32);
            version = ChangeTable(version, k, ContainsEntry($"({version} {k.Smt})"), value);
        }
        st.Stack[^1] = MakeTable(version, false, ref st.Mem);
    }

    bool TableMember(Callee callee, string[] typeArgs, string[] methodArgs, State st, Frame f, int pc)
    {
        string key = Short(callee.Key);
        int at = key.IndexOf("::", StringComparison.Ordinal);
        if (at < 0) return false;
        string owner = key[..at];
        string op = key[(at + 2)..];
        Cond readOnly = Cond.False;
        bool dropsResult = false, viewed = false;
        if (TableView(owner, op, typeArgs, st, callee.Sig.ParameterTypes.Length) is { } view)
        {
            RequireFrameworkMember(callee);
            dropsResult = owner == CollectionInterface && op == "Add";
            (owner, typeArgs) = view;
            viewed = true;
            readOnly = CollectionReadOnly(st.Stack[^(callee.Sig.ParameterTypes.Length + 1)].Table!.Region);
            if (op == "get_IsReadOnly")
            {
                Val of = PopNumber(st);
                NumericGuard(st, _s.Not(Smt.NullOf(of)), "calls get_IsReadOnly of null", f, pc);
                st.Stack.Add(_s.FromCond(readOnly));
                return true;
            }
        }
        if (FSharpSetAlgebra(callee, owner, op, typeArgs, methodArgs, st, f, pc)) return true;
        if (owner is not (DictionaryType or HashSetType or MapType or SetType or MapModule or SetModule))
            return false;
        if (_indices.Count != 0 && !(owner is MapModule or MapType && FSharpMember(callee)
            && op is "TryFind" or "Find" or "get_Item" or "ContainsKey" or "Count" or "get_Count")
            && (!DictionaryRead(callee) || typeArgs.Any(t => Primitive(t) == "String")))
            throw new Unsupported("a collection call inside a quantified predicate");
        // The table model hides storage (including capacity and resizing).
        // Conservatively charge operations that can allocate on a valid call.
        if (f.NoAlloc && TableRules.MayAllocate(op, owner is MapType or SetType or MapModule or SetModule))
            Allocates(st, "calls " + key, f, pc);
        var stack = st.Stack;
        Val Pop() { var v = stack[^1]; stack.RemoveAt(stack.Count - 1); return v; }
        void Guard(Cond ok, string why) => NumericGuard(st, ok, why, f, pc);
        bool module = owner is MapModule or SetModule;
        bool mutable = owner is DictionaryType or HashSetType;
        bool map = owner is DictionaryType or MapType or MapModule;
        string[] types = module ? methodArgs : typeArgs;
        if (!TableRules.ValidSignature(types.Length, map, module, callee.HasThis))
            throw new Unsupported("collection member " + key);
        CheckTableTypes(types, owner is MapType or MapModule);
        Val zero = Smt.Const(0, 32);
        if (module && op == "OfList")
        {
            TableOfList(types, st);
            return true;
        }
        if (module && op == "Empty")
        {
            stack.Add(MakeTable(TableVersion(zero, Absent), false, ref st.Mem));
            return true;
        }

        bool singleton = owner == SetModule && op == "Singleton";
        int argc = TableRules.ArgumentCount(callee.Sig.ParameterTypes.Length, module, singleton);
        if (argc < 0) throw new Unsupported("collection member " + key);
        Val? receiver = module && !singleton ? Pop() : null;
        var args = new Val[argc];
        for (int i = argc - 1; i >= 0; i--) args[i] = Pop();
        receiver ??= singleton ? MakeTable(TableVersion(zero, Absent), false, ref st.Mem) : Pop();
        Guard(_s.Not(Smt.NullOf(receiver)), $"calls {op} of null");
        if (st.Path.K == false) return true;
        bool present = false;
        TableRef table = receiver.Table ?? throw new Unsupported("a collection call on an unknown reference");
        if (mutable != (table.Region >= 0)) throw new Unsupported("incompatible collection types");
        void WriteTable(string next, Cond writes)
        {
            if (present && _tableCounts.ContainsKey(next)) _presentTables.Add(next);
            // A successful Dictionary or HashSet write must leave a representable
            // Count. Bound the result on this path so replacements at the limit
            // remain possible and intermediate set expressions can stay wide.
            Val size = TableCount(next);
            st.Path = _s.And(st.Path, _s.Compare("bvule", size, Smt.Const(int.MaxValue, size.Width)));
            if (_frames.Count != 0)
            {
                Val zeroOffset = Smt.Const(0, 64);
                CheckWrite(st, table.Region, zeroOffset, _s.Ite(writes, Smt.Const(1, 64), zeroOffset), f.Method, pc, f.Caller);
            }
            st.Mem = st.Mem.SetItem(table.Region, next);
        }
        string version = mutable ? st.Mem[table.Region] : table.Version;
        Val count = TableCount(version);
        if (readOnly.K != false && op is "Add" or "Clear" or "Remove" or "set_Item")
        {
            NumericGuard(st, _s.Not(readOnly), ReadOnlyChange, f, pc, "System.NotSupportedException");
            if (st.Path.K == false) return true;
        }
        present = map && _presentTables.Contains(version) &&
            (op is not ("Add" or "TryAdd" or "set_Item") || Smt.NullOf(args[1]).K == false);
        if (owner == MapModule && op == "ForAll" && argc == 1 && FSharpMember(callee))
        {
            stack.Add(_s.FromCond(MapForAll(version, types, args[0], st, f, pc)));
            return true;
        }
        if (owner == HashSetType && callee.Sig.ParameterTypes is ["System.Collections.Generic.IEnumerable`1<!0>"])
        {
            RequireFrameworkMember(callee);
            if (table.HashSetKey != types[0]) throw new Unsupported("unknown HashSet element type");
            HashSetAlgebra(st, f, pc, types[0], op, version, args[0], WriteTable);
            return true;
        }
        if (op is "get_Count" or "Count" or "get_IsEmpty" or "IsEmpty")
        {
            stack.Add(op is "get_Count" or "Count" ? _s.Resize(count, 32, false) : _s.FromCond(_s.Not(_s.NonZero(count))));
            return true;
        }
        if (owner == MapModule && op is "MinKeyValue" or "MaxKeyValue" && argc == 0 && FSharpMember(callee))
        {
            if (f.NoAlloc) Allocates(st, "calls " + key, f, pc);
            stack.Add(MapExtreme(version, types, op == "MinKeyValue", st, f, pc));
            return true;
        }
        if (op == "get_Keys" && viewed && mutable && map)
        {
            stack.Add(KeysOf(st, f, table, version, types[0]));
            return true;
        }
        if (op == "Clear" && mutable)
        {
            WriteTable(TableVersion(zero, Absent), Cond.True);
            return true;
        }
        if (!TableRules.KeyOperation(op, argc, map))
            throw new Unsupported("collection member " + key);
        if (owner == DictionaryType && Primitive(types[0]) == "String")
            Guard(_s.Not(Smt.NullOf(args[0])), "uses a null dictionary key");
        Val k = owner is MapType or MapModule ? MapKey(args[0], types[0], st) : TableKey(args[0], types[0], st);
        // A key depending on a bound index is not a global observation.
        if (_indices.Count == 0) _observedKeys.TryAdd((types[0], k.Smt), k);
        if (_indices.Count == 0 && _keyLists.TryGetValue((table.Region, version), out var listed)) FindKey(st, listed, k);
        string entry = $"({version} {k.Smt})";
        Cond found = _s.And(_s.NonZero(count), ContainsEntry(entry));
        if (!mutable && map && (op == "ContainsKey" || TableRules.ReadsValue(op, argc)))
            NoteMapLookup(version, types, args[0], k, st.Path);
        if (op is "Contains" or "ContainsKey")
        {
            stack.Add(_s.FromCond(found));
            return true;
        }

        Slot? valueSlot = map ? SlotOf(types[1]) : null;
        if (TableRules.ReadsValue(op, argc))
        {
            if (valueSlot == null) throw new Unsupported("collection member " + key);
            Val value = ReadTableValue(entry, valueSlot);
            if (op is "get_Item" or "Find")
            {
                Guard(found, "looks up a missing key");
                stack.Add(value);
                return true;
            }
            if (op == "TryFind")
            {
                stack.Add(NewOption(value, _s.Not(found)));
                return true;
            }
            if (owner != DictionaryType || valueSlot.Kind != 's')
                throw new Unsupported("a collection out argument other than a numeric dictionary value");
            var dest = args[1].Ref ?? throw new Unsupported("a collection lookup without an out address");
            Store(st, dest, _s.Ite(found, value, ZeroScalar(valueSlot)), valueSlot.Bits / 8, f, pc, valueSlot);
            if (op == "TryGetValue")
            {
                stack.Add(_s.FromCond(found));
                return true;
            }
        }

        bool remove = op == "Remove";
        if (owner == DictionaryType && op == "Add")
            Guard(_s.Not(found), "adds a duplicate dictionary key");
        Val? payload = remove ? null : valueSlot != null ? TableValue(args[1], valueSlot, st) : zero;
        string next = ChangeTable(version, k, found, payload, op == "TryAdd");
        if (mutable)
        {
            bool reportsChange = TableRules.ReportsChange(remove, op == "TryAdd", map);
            Cond writes = remove ? found : reportsChange ? _s.Not(found) : Cond.True;
            WriteTable(next, writes);
            if (reportsChange && !dropsResult)
                stack.Add(_s.FromCond(writes));
        }
        else stack.Add(MakeTable(next, false, ref st.Mem));
        return true;
    }
}
