using System.Collections.Immutable;

// Immutable maps and sets carry their version directly. A mutable table's
// aliases all consult the same region in the current path's memory.
sealed record TableRef(string Version, int Region = -1);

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
        || type.StartsWith(SetType + "<", StringComparison.Ordinal);

    // One function per version. Bit 64 signals presence, independent of
    // the payload (including a stored zero). A write shadows just one key.
    const string TableSort = "(_ BitVec 65)";
    const string Absent = "(_ bv0 65)";
    readonly Dictionary<string, Val> _tableCounts = new();
    readonly HashSet<int> _tableRegions = new();
    readonly Dictionary<string, (string Name, string Version, string KeyType)> _tableInputs = new();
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
        => a == b ? a : c.K is bool pick ? (pick ? a : b)
            : TableVersion(_s.Ite(c, TableCount(a), TableCount(b)), $"(ite {c.Smt} ({a} k) ({b} k))");

    Val JoinCollections(Cond c, Val a, Val b)
    {
        Cond nil = _s.Or(_s.And(c, Smt.NullOf(a)), _s.And(_s.Not(c), Smt.NullOf(b)));
        if (a.IsNullLiteral || b.IsNullLiteral)
            return (a.IsNullLiteral ? b : a) with { Null = nil };
        if (a.Some != null && b.Some != null)
            return a with { Some = _s.Ite(c, a.Some, b.Some), Null = nil };
        if (a.Table != null && b.Table != null)
        {
            if (a.Table == b.Table) return a with { Null = nil };
            if (a.Table.Region < 0 && b.Table.Region < 0)
                return a with { Table = new(JoinTables(c, a.Table.Version, b.Table.Version)), Null = nil };
        }
        throw new Unsupported("different mutable collection references meet");
    }

    Val MakeTable(string version, bool mutable, ref ImmutableDictionary<int, string> mem)
    {
        int region = -1;
        if (mutable)
        {
            region = _regions.Count;
            // One logical byte for the whole table in Prove.Modifies. No
            // array segment can grant permission to mutate this region.
            _regions.Add(new("collection", Smt.Const(1, 64), Logical: true));
            _tableRegions.Add(region);
            mem = mem.SetItem(region, version);
        }
        return new Val("collection", 0, null) { Table = new(version, region) };
    }

    Val InputTable(string type, string name, Cond nil, ref ImmutableDictionary<int, string> mem)
    {
        var types = World.SplitArgs(type[(type.IndexOf('<') + 1)..^1]);
        CheckTableTypes(types);
        Val count = _s.Fresh("table_count" + _tableInputs.Count, 32);
        _inputs.Add((count.Smt, ScalarSlot("Int32"), 32));
        _s.Defs.Append($"(assert (bvsge {count.Smt} (_ bv0 32)))\n");
        string entries = "entries" + _tableCounts.Count;
        _s.Defs.Append($"(declare-fun {entries} ((_ BitVec 64)) {TableSort})\n");
        // Empty implies no key. For other sizes, the unknown entries
        // overapproximate the possible contents of an input collection.
        string version = TableVersion(count, $"(ite (= {count.Smt} (_ bv0 32)) {Absent} ({entries} k))");
        _tableInputs.Add(count.Smt, (name, version, types[0]));
        return MakeTable(version, MutableTable(type), ref mem) with { Null = nil };
    }

    // Each distinct observed key present on entry accounts for one item.
    // Ask about the original functions even for lookups after add/remove.
    // An unobserved key may account for the rest of the count.
    void ConstrainTableCounts()
    {
        foreach (var group in _tableInputs.Values.GroupBy(t => t.KeyType))
        {
            var keys = _observedKeys.Where(k => k.Key.Type == group.Key).Select(k => k.Value).ToArray();
            Slot slot = SlotOf(group.Key);
            int bits = slot.Type == "Boolean" ? 1 : slot.Bits;
            bool finite = slot.Kind == 's' && bits < 31;
            if (!finite && keys.Length < 2) continue;
            var first = new Cond[keys.Length];
            for (int i = 0; i < keys.Length; i++)
            {
                first[i] = Cond.True;
                for (int j = 0; j < i; j++)
                    first[i] = _s.And(first[i], _s.Not(_s.Compare("=", keys[i], keys[j])));
            }
            foreach (var (_, version, _) in group)
            {
                Val count = TableCount(version);
                Val seen = Smt.Const(0, 32);
                Val available = Smt.Const(finite ? 1UL << bits : 0, 32);
                for (int i = 0; i < keys.Length; i++)
                {
                    Cond present = ContainsEntry($"({version} {keys[i].Smt})");
                    seen = _s.Binary("bvadd", seen, _s.FromCond(_s.And(first[i], present)));
                    // Every distinct missing key reduces the maximum possible count.
                    if (finite)
                        available = _s.Binary("bvsub", available, _s.FromCond(_s.And(first[i], _s.Not(present))));
                }
                _s.Defs.Append($"(assert (bvule {seen.Smt} {count.Smt}))\n");
                if (finite)
                    _s.Defs.Append($"(assert (bvule {count.Smt} {available.Smt}))\n");
            }
        }
    }

    void CheckTableTypes(string[] types)
    {
        for (int i = 0; i < types.Length; i++)
        {
            if (Primitive(types[i]) == "String") continue;
            Slot slot = SlotOf(types[i]);
            if (slot.Kind != 's' || IsStruct(slot) || slot.Bits > 64 || types[i].EndsWith('*')
                || i == 0 && slot.Number != NumberKind.Bits)
                throw new Unsupported("collection " + (i == 0 ? "key" : "value") + " of type " + types[i]);
        }
    }

    bool TableConstructor(Callee callee, State st, Frame f, int pc)
    {
        string member = Short(callee.Key);
        if (member == "System.Tuple`2::.ctor" && callee.Sig.ParameterTypes.Length == 2)
        {
            var pair = ImmutableStack<Val>.Empty.Push(st.Stack[^1]).Push(st.Stack[^2]);
            st.Stack.RemoveRange(st.Stack.Count - 2, 2);
            st.Stack.Add(new Val("pair", 0, null) { Items = pair });
            return true;
        }
        if (member is SetType + "::.ctor" or MapType + "::.ctor" && callee.Sig.ParameterTypes.Length == 1)
        {
            TableOfList(callee.TypeArgs.Select(t => Subst(t, f.TypeArgs)).ToArray(), st);
            return true;
        }
        if (member is not (DictionaryType + "::.ctor" or HashSetType + "::.ctor")) return false;
        CheckTableTypes(callee.TypeArgs.Select(t => Subst(t, f.TypeArgs)).ToArray());
        if (callee.Sig.ParameterTypes is ["Int32"])
        {
            Val capacity = PopNumber(st);
            NumericGuard(st, _s.Compare("bvsge", capacity, Smt.Const(0, 32)), "negative collection capacity", f, pc);
        }
        else if (callee.Sig.ParameterTypes.Length != 0)
            throw new Unsupported("a collection constructor with a comparer or source");
        st.Stack.Add(MakeTable(TableVersion(Smt.Const(0, 32), Absent), true, ref st.Mem));
        return true;
    }

    // String keys are compared by content. Reuse an earlier key's number
    // only on paths on which that key was actually observed.
    readonly List<(Val Text, Val Id, Cond Path)> _tableStrings = new();

    Val TableKey(Val key, string type, State st)
    {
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

    Val TableValue(Val value, Slot slot, State st) => slot.Kind == 't'
        ? StringIdToStore(value, st.Path) : StoreTo(value, slot);

    Cond ContainsEntry(string entry) => _s.Name($"(= ((_ extract 64 64) {entry}) #b1)");

    string ChangeTable(string version, Val k, Cond found, Val value, bool tryAdd = false)
    {
        Val count = TableCount(version);
        string updated = Absent;
        if (value != null)
        {
            updated = $"(concat #b1 {_s.Resize(value, 64, false).Smt})";
            if (tryAdd) updated = $"(ite {found.Smt} ({version} {k.Smt}) {updated})";
        }
        Val nextCount = value == null ? _s.Binary("bvsub", count, _s.FromCond(found))
            : _s.Binary("bvadd", count, _s.FromCond(_s.Not(found)));
        return TableVersion(nextCount, $"(ite (= k {k.Smt}) {updated} ({version} k))");
    }

    // F# emits a list of Tuple<K,V> for Map.ofList and may inline
    // Set.ofList to the FSharpSet constructor. Process in source order.
    void TableOfList(string[] types, State st)
    {
        CheckTableTypes(types);
        var list = st.Stack[^1];
        if (list.Smt != "list" || list.Items == null || _indices.Count > 0)
            throw new Unsupported("a collection source other than an F# list literal");
        string version = TableVersion(Smt.Const(0, 32), Absent);
        foreach (Val item in list.Items)
        {
            bool map = types.Length == 2;
            if (map && item.Smt != "pair") throw new Unsupported("a map entry other than a pair");
            Val k = TableKey(map ? item.Items.Peek() : item, types[0], st);
            Val value = map ? TableValue(item.Items.Pop().Peek(), SlotOf(types[1]), st) : Smt.Const(0, 32);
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
        if (owner is not (DictionaryType or HashSetType or MapType or SetType or MapModule or SetModule or OptionType or ListType))
            return false;
        if (_indices.Count != 0)
            throw new Unsupported("a collection call inside a quantified predicate");
        string op = key[(at + 2)..];
        // The table model hides storage (including capacity and resizing).
        // Conservatively charge operations that can allocate on a valid call.
        if (f.Allocations != AllocationScope.None && (op is "Add" or "TryAdd" or "set_Item"
            or "Singleton" or "OfList" or "Cons" or "TryFind"
            || op == "Remove" && owner is MapType or SetType or MapModule or SetModule))
            Allocates(st, "calls " + key, f, pc);
        var stack = st.Stack;
        Val Pop() { var v = stack[^1]; stack.RemoveAt(stack.Count - 1); return v; }
        void Guard(Cond ok, string why) => NumericGuard(st, ok, why, f, pc);
        if (owner == ListType)
        {
            if (op == "get_Empty")
                stack.Add(new Val("list", 0, null) { Items = ImmutableStack<Val>.Empty });
            else if (op == "Cons" && Pop() is { Smt: "list", Items: { } items })
                stack.Add(new Val("list", 0, null) { Items = items.Push(Pop()) });
            else throw new Unsupported("F# list member " + op);
            return true;
        }
        if (owner == OptionType)
        {
            if (op != "get_Value") throw new Unsupported("option member " + op);
            Val option = Pop();
            Guard(_s.Not(Smt.NullOf(option)), "reads the value of None");
            if (option.Some != null) stack.Add(option.Some);
            else if (st.Path.K != false) throw new Unsupported("an option other than a map lookup");
            return true;
        }

        bool module = owner is MapModule or SetModule;
        bool mutable = owner is DictionaryType or HashSetType;
        bool map = owner is DictionaryType or MapType or MapModule;
        string[] types = module ? methodArgs : typeArgs;
        if (types.Length != (map ? 2 : 1) || !module && !callee.HasThis)
            throw new Unsupported("collection member " + key);
        CheckTableTypes(types);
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
        int argc = callee.Sig.ParameterTypes.Length - (module && !singleton ? 1 : 0);
        if (argc < 0) throw new Unsupported("collection member " + key);
        Val receiver = module && !singleton ? Pop() : null;
        var args = new Val[argc];
        for (int i = argc - 1; i >= 0; i--) args[i] = Pop();
        receiver ??= singleton ? MakeTable(TableVersion(zero, Absent), false, ref st.Mem) : Pop();
        Guard(_s.Not(Smt.NullOf(receiver)), $"calls {op} of null");
        if (st.Path.K == false) return true;
        TableRef table = receiver.Table ?? throw new Unsupported("a collection call on an unknown reference");
        if (mutable != (table.Region >= 0)) throw new Unsupported("incompatible collection types");
        void WriteTable(string next, Cond writes)
        {
            if (_frames.Count != 0)
            {
                Val zeroOffset = Smt.Const(0, 64);
                CheckWrite(st, table.Region, zeroOffset, _s.Ite(writes, Smt.Const(1, 64), zeroOffset), f.Method, pc);
            }
            st.Mem = st.Mem.SetItem(table.Region, next);
        }
        string version = mutable ? st.Mem[table.Region] : table.Version;
        Val count = TableCount(version);
        if (op is "get_Count" or "Count" or "get_IsEmpty" or "IsEmpty")
        {
            stack.Add(op is "get_Count" or "Count" ? count : _s.FromCond(_s.Compare("=", count, zero)));
            return true;
        }
        if (op == "Clear" && mutable)
        {
            WriteTable(TableVersion(zero, Absent), Cond.True);
            return true;
        }
        if (op is not ("Contains" or "ContainsKey" or "get_Item" or "Find" or "TryFind" or "TryGetValue"
            or "Add" or "TryAdd" or "set_Item" or "Remove" or "Singleton") || argc is < 1 or > 2)
            throw new Unsupported("collection member " + key);
        if (owner == DictionaryType && Primitive(types[0]) == "String")
            Guard(_s.Not(Smt.NullOf(args[0])), "uses a null dictionary key");
        Val k = TableKey(args[0], types[0], st);
        _observedKeys.TryAdd((types[0], k.Smt), k);
        string entry = $"({version} {k.Smt})";
        Cond found = _s.And(_s.NonZero(count), ContainsEntry(entry));
        if (op is "Contains" or "ContainsKey")
        {
            stack.Add(_s.FromCond(found));
            return true;
        }

        Slot valueSlot = map ? SlotOf(types[1]) : null;
        if (op is "get_Item" or "Find" or "TryFind" or "TryGetValue" || op == "Remove" && argc == 2)
        {
            if (!map) throw new Unsupported("collection member " + key);
            int bits = valueSlot.Type == "Boolean" ? 1 : valueSlot.Bits;
            Val value = valueSlot.Kind == 't' ? StringOf(_s.Name($"((_ extract 31 0) {entry})", 32))
                : ReadScalar(_s.Name($"((_ extract {bits - 1} 0) {entry})", bits), valueSlot);
            if (op is "get_Item" or "Find")
            {
                Guard(found, "looks up a missing key");
                stack.Add(value);
                return true;
            }
            if (op == "TryFind")
            {
                stack.Add(new Val("option", 0, null, Null: _s.Not(found)) { Some = value });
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
        Val payload = remove ? null : map ? TableValue(args[1], valueSlot, st) : zero;
        string next = ChangeTable(version, k, found, payload, op == "TryAdd");
        if (mutable)
        {
            bool reportsChange = remove || op == "TryAdd" || !map;
            Cond writes = remove ? found : reportsChange ? _s.Not(found) : Cond.True;
            WriteTable(next, writes);
            if (reportsChange)
                stack.Add(_s.FromCond(writes));
        }
        else stack.Add(MakeTable(next, false, ref st.Mem));
        return true;
    }
}
