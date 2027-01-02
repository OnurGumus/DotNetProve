sealed partial class Proof
{
    const string SetInterface = "System.Collections.Generic.ISet`1";
    const string ReadOnlySet = "System.Collections.Generic.IReadOnlySet`1";
    const string DictionaryInterface = "System.Collections.Generic.IDictionary`2";
    const string ReadOnlyDictionary = "System.Collections.Generic.IReadOnlyDictionary`2";
    const string PairType = "System.Collections.Generic.KeyValuePair`2";

    // An interface input can have any implementation. Assume it stores its
    // elements like the standard collections do. It can still be a List<T>,
    // an array or a read-only wrapper, so nothing here may depend on which.
    // Set holds when it has no two equal items, and Keeps when adding one
    // always puts it at the end. An ICollection<T> can be either.
    sealed record StandardInput(string Item, Cond ReadOnly, Cond Fixed, bool Set, Cond Rejects, bool Keeps)
    {
        // The keys of a dictionary that the method holds already.
        public bool View { get; init; }
    }

    readonly Dictionary<int, StandardInput> _standardLists = [];
    readonly Dictionary<int, StandardInput> _standardTables = [];

    const string StandardCollection = "Standard collection behavior";

    static bool DictionaryView(string type) => type.EndsWith('>') && OpenName(type) is DictionaryInterface or ReadOnlyDictionary;
    static bool SetView(string type) => type.EndsWith('>') && OpenName(type) is SetInterface or ReadOnlySet;

    // The list that can stand for an interface input. A set is a list that
    // never holds one item twice.
    string? StandardListOf(string type)
    {
        int open = type.IndexOf('<');
        if (open < 0 || !type.EndsWith('>') || type[..open] is not (ListInterface or CollectionInterface or ReadOnlyList or ReadOnlyCount
            or EnumerableType or SetInterface or ReadOnlySet))
            return null;
        string list = ListPrefix + type[(open + 1)..];
        if (list == StringList) return list;
        return ListElem(list) is { } element && !IsStruct(SlotOf(element)) ? list : null;
    }

    // Keys, and a set's text, are looked up by content.
    static string? StandardTableOf(string type) => DictionaryView(type) ? DictionaryType + type[type.IndexOf('<')..]
        : SetView(type) && Primitive(FunctionalTypes(type)[0]) == "String" ? HashSetType + type[type.IndexOf('<')..] : null;

    static bool ListLike(string type) => type.EndsWith('>') &&
        (type.StartsWith(ListPrefix, StringComparison.Ordinal) || CollectionView(type) || OpenName(type) == EnumerableType);

    Slot CollectionSlot(string type, bool callback)
    {
        if (DictionaryView(type) || ListLike(type) && !type.StartsWith(ListPrefix, StringComparison.Ordinal))
            foreach (string part in FunctionalTypes(type)) NeedSharedList(part);
        return (StandardTableOf(type) ?? StandardListOf(type)) is { } known ? SlotOf(known) : ParameterSlot(type, callback);
    }

    // No standard collection is both a List<T> and a set.
    static bool DifferentCollections(string a, string b) =>
        SetView(a) && b.StartsWith(ListPrefix, StringComparison.Ordinal) || SetView(b) && a.StartsWith(ListPrefix, StringComparison.Ordinal);

    void AssumeStandardInputs(MethodRef method, string[] types, Val[] args, string[] names, int first)
    {
        for (int i = 0; i < types.Length; i++)
        {
            bool table = StandardTableOf(types[i]) != null;
            if (!table && StandardListOf(types[i]) == null) continue;
            int? Region(Val v) => table ? v.Table?.Region : v.Strings is { Length: null } text ? text.Region : v.Ref is { Offset.K: 0 } at ? at.Mem : null;
            string item = FunctionalTypes(types[i])[0];
            int region = Region(args[first + i]) ?? throw new Unsupported("a collection input that isn't one object");
            AssumeStandardCollection(method);
            var known = table ? _standardTables : _standardLists;
            if (known.ContainsKey(region)) continue;
            // Every type that the method uses for this object says something.
            var views = types.Where((_, k) => Region(args[first + k]) == region).ToArray();
            string input = names[first + i];
            Cond Unknown(string what)
            {
                Val bit = _s.Fresh(input + "_" + what, 32);
                _inputs.Add((bit.Smt, SlotOf("Boolean"), 32));
                _inputLabels[bit.Smt] = InputName(input) + "." + what;
                _s.Defs.Append($"(assert (bvule {bit.Smt} (_ bv1 32)))\n");
                return _s.NonZero(bit);
            }
            if (views.Any(v => v.StartsWith(ListPrefix, StringComparison.Ordinal) || MutableTable(v)))
                known[region] = new(item, Cond.False, Cond.False, false, Cond.False, true);
            else
            {
                // A class with its own Equals can count two objects as one, or
                // let one in twice after it changes.
                bool distinct = !world.Types.ContainsKey(OpenName(item)) || ReferenceEquality(item);
                bool set = views.Any(SetView), indexed = views.Any(v => OpenName(v) is ListInterface or ReadOnlyList);
                // Only an immutable sorted set is indexed too.
                if (set && indexed) known[region] = new(item, Cond.True, Cond.True, distinct, Cond.True, false);
                else if (!WritesMemory(method) && !views.Any(v => OpenName(v) is ListInterface or CollectionInterface or SetInterface or DictionaryInterface))
                    known[region] = new(item, Cond.True, Cond.True, set && distinct, Cond.True, false);
                else
                {
                    Cond readOnly = Unknown("IsReadOnly");
                    // An array has a fixed size, so it is read-only to
                    // ICollection<T>. Its items can still be replaced.
                    Cond kept = indexed ? _s.And(readOnly, _s.Not(_s.FreshBool(input + "_replaces"))) : readOnly;
                    known[region] = new(item, readOnly, kept, set && distinct, set ? Cond.True : indexed ? Cond.False : _s.FreshBool(input + "_rejects"), indexed);
                }
            }
        }
    }

    // How to show a fact about an input that isn't its value.
    readonly Dictionary<string, string> _inputLabels = [];

    // A wrapper such as AsReadOnly or a view of part of a set changes with
    // the collection it reads. The cases for shared inputs don't cover it.
    void AssumeSeparateCollections() =>
        _assumes[new TrustedAssume(_self, 0, "Assumes no collection input is a live view of another one, such as a read-only wrapper.",
            Clause: "Separate collections") { RuntimeKind = "collection" }] = (Cond.True, Cond.True);

    void AssumeStandardCollection(MethodRef method) =>
        _assumes[new TrustedAssume(method, 0, "Assumes each collection input keeps its elements like a standard .NET collection.",
            Clause: StandardCollection) { RuntimeKind = "collection" }] = (Cond.True, Cond.True);

    // Its type isn't known, whatever the region's layout says.
    void RequireKnownCollectionType(Val value)
    {
        if (value.Ref is { } at && _standardLists.ContainsKey(at.Mem) || value.Table is { } table && _standardTables.ContainsKey(table.Region))
            throw new Unsupported("testing the type of a collection passed as an interface");
    }

    // The input can be a set, a dictionary's keys, an array or an object
    // of a class that is a collection itself. This model connects it only
    // to inputs it represents in the same way. A method that writes memory
    // may reach nothing else that could be the same collection.
    void CheckStandardInputs(MethodRef self)
    {
        var given = _standardLists.Values.Where(l => !l.View).ToList();
        if (given.Count + _standardTables.Count == 0 || !WritesMemory(self)) return;
        static string Sequence(string item) => EnumerableType + "<" + item + ">";
        var lists = given.Select(l => Sequence(l.Item)).ToHashSet();
        // A dictionary's keys and values are collections of their own.
        var tables = _tableInputs.Values.SelectMany(t => t.ValueType == null ? [Sequence(t.KeyType)]
            : new[] { Sequence(t.KeyType), Sequence(t.ValueType), Sequence(PairType + "<" + t.KeyType + "," + t.ValueType + ">") }).ToHashSet();
        bool Implements1(string type, IEnumerable<string> sequences) => sequences.Any(s => Implements(type, s));
        if (given.Concat(_standardTables.Values).GroupBy(l => l.Item).Any(g => g.Count() > 1) ||
            _regions.Where((r, k) => r.PreExisting && !_standardLists.ContainsKey(k)).Any(r => r.Fields?.Type is { } type &&
                type.StartsWith(ListPrefix, StringComparison.Ordinal) && lists.Contains(Sequence(type[ListPrefix.Length..^1]))))
            AssumeSeparateCollections();
        bool Apart(Region r) => _standardLists.ContainsKey(_regions.IndexOf(r)) || r is { IsObject: true, Fields.Type: { } type } &&
            (type.StartsWith(ListPrefix, StringComparison.Ordinal) || !Implements1(type, lists)) ||
            _shared.Values.Any(c => c.Region >= 0 && _regions[c.Region] == r && !Implements1(c.Type, lists));
        if (given.Count != 0 && (_spansOverArrays || lists.Overlaps(tables) || _regions.Any(r => r.PreExisting && !Apart(r))) ||
            _standardTables.Count != 0 && (_regions.Any(r => r is { PreExisting: true, IsObject: true, Fields.Type: { } type } &&
                !type.StartsWith(ListPrefix, StringComparison.Ordinal) && Implements1(type, tables)) ||
                _shared.Values.Any(c => c.Region >= 0 && Implements1(c.Type, tables))))
            throw new Unsupported("a collection input may be another object that this method can change");
    }

    // ---- members called through an interface

    static bool ListViewMember(string key) => key is ReadOnlyList + "::get_Item(Int32)!0" or ReadOnlyCount + "::get_Count()Int32"
        or ListInterface + "::get_Item(Int32)!0" or CollectionInterface + "::get_Count()Int32"
        or ReadOnlyWrapper + "::get_Item(Int32)!0" or ReadOnlyWrapper + "::get_Count()Int32" || ListViewChange(key) || ListViewTest(key);

    static bool ListViewTest(string key) => key is CollectionInterface + "::get_IsReadOnly()Boolean" or CollectionInterface + "::Contains(!0)Boolean"
        or ReadOnlySet + "::Contains(!0)Boolean" or ListInterface + "::IndexOf(!0)Int32";

    static bool ListViewChange(string key) => key is CollectionInterface + "::Add(!0)Void" or CollectionInterface + "::Clear()Void"
        or CollectionInterface + "::Remove(!0)Boolean" or SetInterface + "::Add(!0)Boolean" or ListInterface + "::set_Item(Int32,!0)Void"
        or ListInterface + "::Insert(Int32,!0)Void" or ListInterface + "::RemoveAt(Int32)Void";

    static bool DictionaryViewRead(string? key) => key is DictionaryInterface + "::ContainsKey(!0)Boolean" or ReadOnlyDictionary + "::ContainsKey(!0)Boolean"
        or DictionaryInterface + "::get_Item(!0)!1" or ReadOnlyDictionary + "::get_Item(!0)!1"
        || KeysCall(key);

    static bool KeysCall(string? key) => key is DictionaryInterface + "::get_Keys()" + CollectionInterface + "<!0>"
        or ReadOnlyDictionary + "::get_Keys()" + EnumerableType + "<!0>";

    // Reading a standard collection changes nothing. Execution refuses a
    // receiver that could be anything else.
    bool CollectionRead(Callee callee)
    {
        if (!ListViewGetter(callee)) return false;
        RequireFrameworkMember(callee);
        return true;
    }

    // A method with a contract was proved for standard collections only.
    void PassCollection(State st, MethodRef caller, string type, Val value)
    {
        if (StandardListOf(type) == null && StandardTableOf(type) == null || value.IsNullLiteral || value.Ref is not { Offset.K: 0 } at ||
            at.Mem == EmptyRegion() || _standardLists.ContainsKey(at.Mem)) return;
        if (_regions[at.Mem].Fields?.Type.StartsWith(ListPrefix, StringComparison.Ordinal) != true)
            throw new Unsupported("passing a collection of unknown behavior");
        if (!ExactCollection(st, at.Mem)) AssumeStandardCollection(caller);
    }

    const string ReadOnlyChange = "changes a collection that may be read-only";

    Cond CollectionReadOnly(int region) => _standardLists.GetValueOrDefault(region)?.ReadOnly ??
        _standardTables.GetValueOrDefault(region)?.ReadOnly ?? Cond.False;

    // Nothing ever puts an item into a set twice. State that for the items
    // it holds now, and use it on paths that read them.
    readonly Dictionary<string, Cond> _distinctItems = [];

    void UseDistinctItems(State st, Frame f, int region, Val count, Func<Val, Val> item)
    {
        if (_indices.Count != 0 || _standardLists.GetValueOrDefault(region) is not { Set: true }) return;
        string version = MemoryVersion(st.Mem, region);
        if (!_distinctItems.TryGetValue(version, out var distinct))
        {
            string place = $"place{_distinctItems.Count}";
            _s.Defs.Append($"(declare-fun {place} ((_ BitVec 64)) (_ BitVec 32))\n");
            distinct = Quantify(ZeroIndex, count, st, f, false, false, (i, _) =>
            {
                Val value = _s.Resize(item(i), 64, false);
                _predicateIndices.Add(i.Smt);
                return _s.Name($"(= ({place} {value.Smt}) {i.Smt})");
            });
            _distinctItems.Add(version, distinct);
        }
        st.Path = _s.And(st.Path, distinct);
    }

    // The collection behind an interface. Null when it isn't a table.
    (string Owner, string[] Types)? TableView(string owner, string op, string[] typeArgs, State st, int arguments)
    {
        if (owner is not (CollectionInterface or ReadOnlyCount or SetInterface or ReadOnlySet or DictionaryInterface or ReadOnlyDictionary) ||
            st.Stack.Count <= arguments || st.Stack[^(arguments + 1)].Table is not { Region: >= 0 } table) return null;
        if (owner is DictionaryInterface or ReadOnlyDictionary)
            return table.HashSetKey == null ? (DictionaryType, typeArgs) : null;
        if (table.HashSetKey != null) return table.HashSetKey == typeArgs[0] ? (HashSetType, typeArgs) : null;
        return OpenName(typeArgs[0]) == PairType && op is "get_Count" or "Clear" or "get_IsReadOnly" ? (DictionaryType, FunctionalTypes(typeArgs[0])) : null;
    }

    // Versions of a dictionary in which no value is null.
    readonly HashSet<string> _presentTables = [];

    bool RequiredValue(MethodRef method, int seq, string type)
    {
        if (!DictionaryView(type) || FunctionalTypes(type) is not [var key, var value] || SharedOf(value) == null) return false;
        return method.M.Nullness(method.H, seq, argument: PrimitiveRules.Integral(Primitive(key)) ? 1 : 2) == 1;
    }

    // The method relies on this, so its callers have to establish it.
    void RequirePresentValues(State st, Val table)
    {
        if (Smt.NullOf(table).K == true || table.Table is not { Region: >= 0 } at) return;
        string version = MemoryVersion(st.Mem, at.Region);
        if (!_presentTables.Contains(version) && TableCount(version).K != 0)
            throw new Unsupported("passing a dictionary that may hold a null value");
    }
}
