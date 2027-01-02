using System.Reflection.Metadata;

// System.Collections.Immutable. A value never changes, so none of these
// needs memory. A list or an array is a length and a function from an index
// to an item. A dictionary or a set is one version of a table, like an F#
// map. Each update makes a new value and leaves the old one as it was.
sealed partial class Proof
{
    const string ImmutablePrefix = "System.Collections.Immutable.";
    const string ImmutableAssembly = "System.Collections.Immutable";
    const string ImmutableListType = ImmutablePrefix + "ImmutableList`1";
    const string ImmutableArrayType = ImmutablePrefix + "ImmutableArray`1";
    const string ImmutableMapType = ImmutablePrefix + "ImmutableDictionary`2";
    const string ImmutableSetType = ImmutablePrefix + "ImmutableHashSet`1";
    const string ImmutableInterfaceMap = ImmutablePrefix + "IImmutableDictionary`2";
    const string AsImmutableArray = "System.Runtime.InteropServices.ImmutableCollectionsMarshal::AsImmutableArray(!!0[])" + ImmutableArrayType + "<!!0>`1";
    const string GetImmutableListItems = ImmutableListType + "::GetEnumerator()" + ImmutableListType + "/Enumerator<!0>";
    const string GetImmutableArrayItems = ImmutableArrayType + "::GetEnumerator()" + ImmutableArrayType + "/Enumerator<!0>";

    static bool IsImmutableArray(string? type) => type?.StartsWith(ImmutableArrayType + "<", StringComparison.Ordinal) == true && type.EndsWith('>');
    static bool IsImmutableSequence(string? type) => IsImmutableArray(type) ||
        type?.StartsWith(ImmutableListType + "<", StringComparison.Ordinal) == true && type.EndsWith('>');
    static bool IsImmutableTable(string type) => type.EndsWith('>') && OpenName(type) is ImmutableMapType or ImmutableSetType;

    static bool DirectItems(string? key) => key is GetListEnumerator or GetImmutableListItems or GetImmutableArrayItems;
    static bool MovesItems(string? key) => key is IteratorMove or ListNext
        or ImmutableListType + "/Enumerator::MoveNext()Boolean" or ImmutableArrayType + "/Enumerator::MoveNext()Boolean";
    static bool CurrentItem(string? key) => key is IteratorCurrent or ListCurrent
        or ImmutableListType + "/Enumerator::get_Current()!0" or ImmutableArrayType + "/Enumerator::get_Current()!0";
    static bool ImmutableEnumerator(string type) => OpenName(type) is ImmutableListType + "/Enumerator" or ImmutableArrayType + "/Enumerator";

    static (string Owner, string Op) ImmutableName(Callee c)
    {
        int at = c.Key.IndexOf("::", StringComparison.Ordinal), open = c.Key.IndexOf('(');
        return at < 0 || open < at ? ("", "") : (c.Key[..at], c.Key[(at + 2)..open]);
    }

    // Every member modelled here. None of them writes memory that anyone
    // else can see, and none of them runs a delegate or a custom comparer.
    static bool ImmutableMember(Callee c)
    {
        if (c.Key == AsImmutableArray) return c.ReferencedAssembly is ImmutableAssembly or "System.Runtime";
        if (!c.Key.StartsWith(ImmutablePrefix, StringComparison.Ordinal) || c.ReferencedAssembly != ImmutableAssembly ||
            c.Sig.ParameterTypes.Any(t => t.Contains("Comparer", StringComparison.Ordinal) || t.StartsWith("System.Func`", StringComparison.Ordinal) ||
                t.StartsWith("System.Predicate`", StringComparison.Ordinal))) return false;
        var (owner, op) = ImmutableName(c);
        int count = c.Sig.ParameterTypes.Length;
        return owner switch
        {
            ImmutableListType or ImmutableArrayType => (op, count) is ("get_Item" or "Add" or "RemoveAt" or "Remove" or "Contains" or "IndexOf" or "AddRange", 1)
                or ("get_IsEmpty" or "Clear", 0) or ("Insert" or "SetItem" or "RemoveRange", 2)
                || owner == ImmutableListType && (op, count) is ("get_Count", 0) or ("GetRange", 2)
                || owner == ImmutableArrayType && ((op, count) is ("get_Length" or "get_IsDefault" or "get_IsDefaultOrEmpty" or "AsSpan", 0)
                    || (op, count) is ("op_Equality" or "op_Inequality", 2) && !c.HasThis && !c.Sig.ParameterTypes[0].Contains("Nullable", StringComparison.Ordinal)),
            ImmutableMapType => (op, count) is ("get_Count" or "get_IsEmpty" or "Clear", 0) or ("get_Item" or "ContainsKey" or "Remove", 1)
                or ("Add" or "SetItem" or "TryGetValue", 2),
            ImmutableSetType => (op, count) is ("get_Count" or "get_IsEmpty" or "Clear", 0) or ("Contains" or "Add" or "Remove" or "Union" or "Intersect" or "Except"
                or "SymmetricExcept" or "SetEquals" or "Overlaps" or "IsSubsetOf" or "IsSupersetOf" or "IsProperSubsetOf" or "IsProperSupersetOf", 1),
            ImmutablePrefix + "ImmutableList" => op is "Create" && count <= 1 || (op, count) is ("CreateRange" or "ToImmutableList", 1),
            ImmutablePrefix + "ImmutableArray" => op is "Create" && !(count > 1 && c.Sig.ParameterTypes[^1] == "Int32") || (op, count) is ("CreateRange" or "ToImmutableArray", 1),
            ImmutablePrefix + "ImmutableDictionary" => (op, count) is ("Create", 0) or ("GetValueOrDefault", 2 or 3),
            ImmutablePrefix + "ImmutableHashSet" => op is "Create" && count <= 1,
            _ => false
        };
    }

    // Nothing but TryGetValue writes what its caller can see.
    static bool ImmutableEffectFree(Callee c) => ImmutableMember(c) && ImmutableName(c).Op != "TryGetValue" ||
        c.ReferencedAssembly == ImmutableAssembly && IterationCall(c.Key);

    // Reads alone, for invariants and quantified predicates.
    static bool ImmutableRead(Callee c) => ImmutableMember(c) && ImmutableName(c).Op is "get_Item" or "get_Count" or "get_Length" or "get_IsEmpty"
        or "get_IsDefault" or "get_IsDefaultOrEmpty" or "Contains" or "ContainsKey" or "IndexOf";

    static bool ImmutableEmpty(string field) => field.EndsWith("::Empty", StringComparison.Ordinal) &&
        OpenName(field[..^"::Empty".Length]) is ImmutableListType or ImmutableArrayType or ImmutableMapType or ImmutableSetType;

    // ---- items

    // How an item is kept: the bits of a number or a plain struct, the id of
    // a string or the address of an object.
    sealed record ItemCode(string Type, Slot Slot, int Bits, SharedClass? Shared);

    ItemCode CodeOf(string item)
    {
        CheckElementName(item);
        NeedSharedList(item);
        if (SharedOf(item) is { } shared) return new(item, SlotOf(item), 64, shared);
        if (Primitive(item) == "String") return new(item, SlotOf(item), 32, null);
        var slot = TrySlotOf(item);
        if (slot is not { Kind: 's' } || item.EndsWith('*') || (IsStruct(slot) ? !PackedStruct(item) : slot.Bits > 64))
            throw new Unsupported("an immutable collection of " + TypeShort(item));
        return new(item, slot, TableRules.EntryBits(slot.Type == "Boolean", slot.Bits), null);
    }

    Val ItemRead(ItemCode code, string fn, Val index)
    {
        SharedListRead(index);
        Val raw = _s.Name($"({fn} {index.Smt})", code.Bits);
        return code.Shared != null ? SharedElement(code.Shared, raw) : code.Slot.Kind == 't' ? StringOf(raw) : ReadScalar(raw, code.Slot);
    }

    string ItemBits(ItemCode code, Val value, State st, Frame f) => code.Shared != null ? SharedAddress(code.Shared, value).Smt
        : code.Slot.Kind == 't' ? SequenceStringId(value, st, f).Smt
        : _s.Resize(StoreTo(value, code.Slot), code.Bits, false).Smt;

    Val ItemSequence(ItemCode code, Val length, string fn) =>
        ListValue(new(length, i => ItemRead(code, fn, i)) { Raw = (fn, code.Type) });

    Val ItemSequence(ItemCode code, Val length, Func<string, string> body)
    {
        if (_indices.Count != 0) throw new Unsupported("making an immutable collection inside a quantified predicate");
        _s.ItemFunctions = true;
        return ItemSequence(code, length, _s.ItemFn(code.Bits, body("i")));
    }

    Val EmptySequence(string item)
    {
        var code = CodeOf(item);
        return ItemSequence(code, ZeroIndex, _ => $"(_ bv0 {code.Bits})");
    }

    ListV JoinItemFunctions(Cond c, ListV a, ListV b)
    {
        var (x, item) = a.Raw!.Value;
        var code = CodeOf(item);
        string fn = x == b.Raw!.Value.Fn ? x : _s.ItemFn(code.Bits, $"(ite {c.Smt} ({x} i) ({b.Raw.Value.Fn} i))");
        return ItemSequence(code, _s.Ite(c, a.Length, b.Length), fn).List!;
    }

    // Any list: an input, a result or a local that a loop changes.
    Val AnySequence(string type, string name, Cond? nil, bool nonNull, bool input)
    {
        var code = CodeOf(FunctionalTypes(type)[0]);
        Val length = _s.Fresh(name + "$2e$Length", 32);
        if (input) _inputs.Add((length.Smt, SlotOf("Int32"), 32));
        int most = IsImmutableArray(type) ? (int)MaxArrayLength : int.MaxValue;
        _s.Defs.Append($"(assert (bvule {length.Smt} (_ bv{most} 32)))\n");
        string fn = name + "_items";
        _s.Defs.Append($"(declare-fun {fn} ((_ BitVec 32)) (_ BitVec {code.Bits}))\n");
        if (code.Shared is { } shared)
        {
            string body = ObjectItem(shared, $"({fn} i)", input, nonNull);
            fn = _s.ItemFn(64, body);
        }
        else if (nonNull && code.Slot.Kind == 't')
            fn = _s.ItemFn(32, $"(ite (= ({fn} i) (_ bv0 32)) (_ bv1 32) ({fn} i))");
        _s.ItemFunctions = true;
        var value = ItemSequence(code, length, fn) with { Null = nil };
        if (input) _listInputs[name] = (value.List!, code.Type);
        return value;
    }

    // The items of a collection as they are now.
    (ItemCode Code, Val Length, string Fn) SourceItems(State st, Val source, string item, string what, Frame f, int pc)
    {
        var code = CodeOf(item);
        source = HeldValue(st, source);
        if (source is { Smt: "read-only list", Items: { } owner }) source = owner.Peek();
        if (source.Smt != "span")
        {
            NumericGuard(st, _s.Not(Smt.NullOf(source)), "passes null to " + what, f, pc, "System.ArgumentNullException");
            if (st.Path.K == false) return (code, ZeroIndex, "");
        }
        if (source is { Smt: "span", Span.Length.K: 0 }) return (code, ZeroIndex, EmptySequence(item).List!.Raw!.Value.Fn);
        if (source.List?.Raw is { } raw && raw.Item == item) return (code, source.List.Length, raw.Fn);
        if (source.Strings != null || code.Slot.Kind == 't' && _inlineBuffers.GetValueOrDefault(source.Span?.Mem ?? -1).Code == null) throw new Unsupported(what + " from this source of strings");
        SpanV items;
        if (WholeArray(source) is int array && _regions[array].ArrayOf == ArrayElem(item))
            items = source.Span! with { Length = ReadArrayLength(st, source, f, pc) };
        else if (source is { Smt: "span", Span: { } span } && code.Shared == null && !IsStruct(code.Slot) && span.ElemBytes * 8 == code.Slot.Bits)
            items = span;
        else if (source is { Smt: "span", Span: { } filled } && (_inlineBuffers.GetValueOrDefault(filled.Mem).Code is { } kept && kept.Type == item || _regions[filled.Mem].ArrayOf == ArrayElem(item) && code.Shared != null))
            items = filled;
        else if (source.Ref is { Offset.K: 0 } at && _regions[at.Mem].Fields?.Type == ListPrefix + item + ">" && ListElem(ListPrefix + item + ">") != null)
        {
            if (!ExactCollection(st, at.Mem)) AssumeStandardCollection(f.Method);
            UseArray(st, at.Mem, f.Method, pc);
            items = ListElements(st, at.Mem, code.Shared != null ? AddressBytes : ListElementBytes(code.Slot), "get_Item", ListStorageBytes(code.Slot));
        }
        else throw new Unsupported(what + " from this source");
        UseSpan(st, items, f.Method, pc);
        if (_indices.Count != 0) throw new Unsupported("making an immutable collection inside a quantified predicate");
        string memory = MemoryVersion(st.Mem, items.Mem);
        string place = $"(bvadd {items.Start.Smt} (bvmul ((_ zero_extend 32) i) (_ bv{items.ElemBytes} 64)))";
        string bytes = string.Join(" ", Enumerable.Range(0, items.ElemBytes).Reverse().Select(k => $"({memory} (bvadd {place} (_ bv{k} 64)))"));
        string value = items.ElemBytes == 1 ? bytes : $"(concat {bytes})";
        if (code.Bits == 1) value = $"(ite (= {value} #x00) #b0 #b1)";
        else if (items.ElemBytes * 8 != code.Bits) throw new Unsupported(what + " from this source");
        _s.ItemFunctions = true;
        return (code, items.Length, _s.ItemFn(code.Bits, value));
    }

    // ---- members of lists and arrays

    bool ImmutableCall(Callee callee, string[] typeArgs, string[] methodArgs, State st, Frame f, int pc)
    {
        if (!callee.Key.StartsWith(ImmutablePrefix, StringComparison.Ordinal) && callee.Key != AsImmutableArray || IterationCall(callee.Key)) return false;
        if (!ImmutableMember(callee)) return false;
        var (owner, op) = ImmutableName(callee);
        if (owner is ImmutableMapType or ImmutableSetType or ImmutablePrefix + "ImmutableDictionary" or ImmutablePrefix + "ImmutableHashSet")
            return ImmutableTableCall(callee, owner, op, owner is ImmutableMapType or ImmutableSetType ? typeArgs : methodArgs, st, f, pc);
        var stack = st.Stack;
        bool array = owner is ImmutableArrayType or ImmutablePrefix + "ImmutableArray" || callee.Key == AsImmutableArray;
        string type = array ? "ImmutableArray" : "ImmutableList", item = (callee.HasThis || callee.MethodArgs.Length == 0 ? typeArgs : methodArgs)[0];
        var args = new Val[callee.Sig.ParameterTypes.Length];
        for (int i = args.Length - 1; i >= 0; i--) args[i] = PopNumber(st);
        void Makes(Cond? unless = null) { if (f.NoAlloc) Allocates(st, $"calls {type}.{op}", f, pc, unless); }
        Val Grown(Val a, Val b)
        {
            Val size = _s.Binary("bvadd", a, b);
            NumericGuard(st, _s.And(_s.Compare("bvule", a, size), _s.Compare("bvule", size, Smt.Const(array ? MaxArrayLength : int.MaxValue, 32))),
                array ? "grows an ImmutableArray past .NET's longest array" : "grows an ImmutableList past Int32.MaxValue items", f, pc);
            return size;
        }
        if (!callee.HasThis && op is "op_Equality" or "op_Inequality")
        {
            // Two arrays are equal when they share storage.
            Val a = HeldValue(st, args[0]), b = HeldValue(st, args[1]);
            Cond x = Smt.NullOf(a), y = Smt.NullOf(b);
            Cond same = x.K == true ? y : y.K == true ? x : ReferenceEquals(a.List, b.List) ? _s.Or(_s.And(x, y), _s.And(_s.Not(x), _s.Not(y)))
                : throw new Unsupported("comparing the storage of two ImmutableArrays");
            stack.Add(_s.FromCond(op == "op_Equality" ? same : _s.Not(same)));
            return true;
        }
        if (!callee.HasThis)
        {
            if (op == "AsImmutableArray" && !FreshLiteral(st, f, pc, args[0])) throw new Unsupported("AsImmutableArray of an array that something else may change");
            Makes(op == "AsImmutableArray" || args.Length == 0 ? Cond.True : null);
            if (op != "Create" || args.Length == 1 && callee.Sig.ParameterTypes[0] != "!!0")
            {
                var (_, length, fn) = SourceItems(st, args[0], item, $"{type}.{op}", f, pc);
                if (st.Path.K == false) return true;
                if (array && source(args[0])) Grown(length, ZeroIndex);
                stack.Add(ItemSequence(CodeOf(item), length, fn));
                return true;
                bool source(Val v) => HeldValue(st, v).List?.Raw != null;
            }
            var made = CodeOf(item);
            string[] given = args.Select(a => ItemBits(made, a, st, f)).ToArray();
            stack.Add(ItemSequence(made, Smt.Const((ulong)given.Length, 32), i =>
                given.Index().Reverse().Aggregate($"(_ bv0 {made.Bits})", (rest, x) => $"(ite (= {i} (_ bv{x.Index} 32)) {x.Item} {rest})")));
            return true;
        }

        Val self = HeldValue(st, PopNumber(st));
        Cond nil = Smt.NullOf(self);
        if (op == "get_IsDefault")
        {
            stack.Add(_s.FromCond(nil));
            return true;
        }
        if (op == "get_IsDefaultOrEmpty")
        {
            stack.Add(_s.FromCond(self.List == null ? Cond.True : _s.Or(nil, _s.Not(_s.NonZero(self.List.Length)))));
            return true;
        }
        if (op == "AsSpan")
        {
            // A default array gives an empty span.
            var viewed = ViewItems(self.List ?? EmptySequence(item).List!);
            stack.Add(new("span", 0, null, Span: nil.K == false ? viewed : viewed with { Length = _s.Ite(nil, ZeroIndex, viewed.Length) }));
            return true;
        }
        NumericGuard(st, _s.Not(nil), array ? $"uses a default ImmutableArray in {op}" : $"calls ImmutableList.{op} on null", f, pc, "System.NullReferenceException");
        if (st.Path.K == false) return true;
        if (self.List is not { Raw: { } raw } list || raw.Item != item) throw new Unsupported($"{type}.{op} on an unknown value");
        Val count = list.Length;
        void InRange(Val index, string what, bool end = false) => NumericGuard(st, _s.Compare(end ? "bvule" : "bvult", index, count), what, f, pc,
            array && op == "get_Item" ? "System.IndexOutOfRangeException" : "System.ArgumentOutOfRangeException");
        if (op is "get_Count" or "get_Length" or "get_IsEmpty")
        {
            stack.Add(op == "get_IsEmpty" ? _s.FromCond(_s.Not(_s.NonZero(count))) : count);
            return true;
        }
        if (op == "get_Item")
        {
            InRange(args[0], $"indexes an {type} out of range");
            if (st.Path.K != false) stack.Add(list.At(args[0]));
            return true;
        }
        var code = CodeOf(item);
        string old = raw.Fn;
        if (op is "Contains" or "IndexOf" or "Remove")
        {
            Val found = ItemIndex(st, code, list, args[0], f);
            Cond held = _s.Not(_s.Compare("=", found, Smt.Const(0xFFFFFFFF, 32)));
            if (op == "IndexOf") stack.Add(found);
            else if (op == "Contains") stack.Add(_s.FromCond(held));
            else
            {
                Makes();
                stack.Add(ItemSequence(code, _s.Binary("bvsub", count, _s.FromCond(held)), i => $"({old} (ite (bvult {i} {found.Smt}) {i} (bvadd {i} (_ bv1 32))))"));
            }
            return true;
        }
        Makes(op == "Clear" ? Cond.True : null);
        switch (op)
        {
            case "Clear":
                stack.Add(EmptySequence(item));
                return true;
            case "Add":
            {
                string added = ItemBits(code, args[0], st, f);
                stack.Add(ItemSequence(code, Grown(count, OneIndex), i => $"(ite (= {i} {count.Smt}) {added} ({old} {i}))"));
                return true;
            }
            case "SetItem":
            {
                InRange(args[0], $"indexes an {type} out of range");
                string put = ItemBits(code, args[1], st, f);
                stack.Add(ItemSequence(code, count, i => $"(ite (= {i} {args[0].Smt}) {put} ({old} {i}))"));
                return true;
            }
            case "Insert":
            {
                InRange(args[0], $"inserts into an {type} out of range", end: true);
                string put = ItemBits(code, args[1], st, f);
                stack.Add(ItemSequence(code, Grown(count, OneIndex), i =>
                    $"(ite (bvult {i} {args[0].Smt}) ({old} {i}) (ite (= {i} {args[0].Smt}) {put} ({old} (bvsub {i} (_ bv1 32)))))"));
                return true;
            }
            case "RemoveAt":
                InRange(args[0], $"removes from an {type} out of range");
                stack.Add(ItemSequence(code, _s.Binary("bvsub", count, OneIndex), i => $"({old} (ite (bvult {i} {args[0].Smt}) {i} (bvadd {i} (_ bv1 32))))"));
                return true;
            case "RemoveRange" or "GetRange":
            {
                // 0 <= index <= Count and 0 <= count <= Count - index.
                var (index, length) = (args[0], args[1]);
                NumericGuard(st, _s.And(_s.Compare("bvule", index, count), _s.Compare("bvule", length, _s.Binary("bvsub", count, index))),
                    $"takes a range outside an {type}", f, pc, "System.ArgumentOutOfRangeException");
                stack.Add(op == "GetRange" ? ItemSequence(code, length, i => $"({old} (bvadd {index.Smt} {i}))")
                    : ItemSequence(code, _s.Binary("bvsub", count, length), i => $"({old} (ite (bvult {i} {index.Smt}) {i} (bvadd {i} {length.Smt})))"));
                return true;
            }
            case "AddRange":
            {
                var (_, length, fn) = SourceItems(st, args[0], item, $"{type}.AddRange", f, pc);
                if (st.Path.K == false) return true;
                stack.Add(ItemSequence(code, Grown(count, length), i => $"(ite (bvult {i} {count.Smt}) ({old} {i}) ({fn} (bvsub {i} {count.Smt})))"));
                return true;
            }
        }
        throw new Unsupported($"{type}.{op}");
    }

    readonly Dictionary<(string Fn, string Length, string Value), (Val Index, Cond First)> _itemSearches = [];

    // The first index of an item, or -1. It is compared as the default
    // comparer does, so the type must not bring its own equality.
    Val ItemIndex(State st, ItemCode code, ListV list, Val item, Frame f)
    {
        if (code.Shared != null ? !ReferenceEquality(code.Type) : code.Slot.Kind != 's' || code.Slot.Number != NumberKind.Bits || IsStruct(code.Slot))
            throw new Unsupported("searching an immutable collection of " + TypeShort(code.Type));
        string fn = list.Raw!.Value.Fn, value = ItemBits(code, item, st, f);
        Cond At(Val i) => _s.Name($"(= ({fn} {i.Smt}) {value})");
        Val none = Smt.Const(0xFFFFFFFF, 32);
        if (list.Length.K is ulong n && n <= 64)
        {
            Val known = none;
            for (ulong k = n; k-- > 0;) known = _s.Ite(At(Smt.Const(k, 32)), Smt.Const(k, 32), known);
            return known;
        }
        if (_indices.Count != 0) throw new Unsupported("searching an immutable collection inside a quantified predicate");
        RequireExactWitness("IndexOf");
        if (!_itemSearches.TryGetValue((fn, list.Length.Smt, value), out var search))
        {
            Val r = _s.Fresh($"item_index{_itemSearches.Count}", 32);
            string hit = _s.And(_s.Compare("bvult", r, list.Length), At(r)).Smt;
            _s.Defs.Append($"(assert (or (= {r.Smt} #xffffffff) {hit}))\n");
            // Nothing before it matches, or nothing at all.
            Cond first = Quantify(ZeroIndex, list.Length, st, f, false, false, (i, _) =>
            {
                _predicateIndices.Add(i.Smt);
                return _s.Or(_s.Not(_s.Compare("bvult", i, r)), _s.Not(At(i)));
            });
            search = _itemSearches[(fn, list.Length.Smt, value)] = (r, first);
        }
        st.Path = _s.And(st.Path, search.First);
        _s.ArrayIndices.Add(search.Index.Smt);
        _s.NoteAccess(search.Index.Smt);
        return search.Index;
    }

    // IReadOnlyList<T> and the others, on an immutable list or a boxed array.
    bool ImmutableView(Callee callee, string[] typeArgs, State st, Frame f, int pc)
    {
        if (!callee.HasThis || typeArgs is not [var item] || !ListViewMember(callee.Key) || callee.Key.StartsWith(ReadOnlyWrapper, StringComparison.Ordinal) ||
            st.Stack[^(callee.Sig.ParameterTypes.Length + 1)].List is not { Raw: { } raw } list || raw.Item != item) return false;
        RequireFrameworkMember(callee);
        var args = new Val[callee.Sig.ParameterTypes.Length];
        for (int i = args.Length - 1; i >= 0; i--) args[i] = PopNumber(st);
        NumericGuard(st, _s.Not(Smt.NullOf(PopNumber(st))), "calls a null collection", f, pc, "System.NullReferenceException");
        if (st.Path.K == false) return true;
        if (ListViewChange(callee.Key))
        {
            NumericGuard(st, Cond.False, "changes an immutable collection", f, pc, "System.NotSupportedException");
            return true;
        }
        switch (ImmutableName(callee).Op)
        {
            case "get_Count": st.Stack.Add(list.Length); break;
            case "get_IsReadOnly": st.Stack.Add(OneIndex); break;
            case "get_Item":
                // The two collections throw different exceptions.
                NumericGuard(st, _s.Compare("bvult", args[0], list.Length), "indexes an immutable collection out of range", f, pc);
                if (st.Path.K != false) st.Stack.Add(list.At(args[0]));
                break;
            case var op:
                Val found = ItemIndex(st, CodeOf(item), list, args[0], f);
                st.Stack.Add(op == "IndexOf" ? found : _s.FromCond(_s.Not(_s.Compare("=", found, Smt.Const(0xFFFFFFFF, 32)))));
                break;
        }
        return true;
    }

    // ---- dictionaries and sets

    Val EmptyTable(State st, string type)
    {
        CheckTableTypes(FunctionalTypes(type));
        return MakeTable(TableVersion(ZeroIndex, Absent), false, ref st.Mem);
    }

    Val ImmutableEmptyValue(string type, State st) => IsImmutableTable(type) ? EmptyTable(st, type) : EmptySequence(FunctionalTypes(type)[0]);

    bool ImmutableTableCall(Callee callee, string owner, string op, string[] types, State st, Frame f, int pc)
    {
        if (_indices.Count != 0 && (!ImmutableRead(callee) || types.Any(t => Primitive(t) == "String")))
            throw new Unsupported("a collection call inside a quantified predicate");
        CheckTableTypes(types);
        bool map = types.Length == 2, member = callee.HasThis;
        string name = (map ? "ImmutableDictionary." : "ImmutableHashSet.") + op;
        var stack = st.Stack;
        var args = new Val[callee.Sig.ParameterTypes.Length];
        for (int i = args.Length - 1; i >= 0; i--) args[i] = PopNumber(st);
        void Makes() { if (f.NoAlloc) Allocates(st, "calls " + name, f, pc); }
        void Result(string next) => stack.Add(MakeTable(next, false, ref st.Mem));
        Val Key(Val key)
        {
            if (map && Primitive(types[0]) == "String")
                NumericGuard(st, _s.Not(Smt.NullOf(key)), "uses a null dictionary key", f, pc, "System.ArgumentNullException");
            Val k = TableKey(key, types[0], st);
            // A key depending on a bound index is not a global observation.
            if (_indices.Count == 0) _observedKeys.TryAdd((types[0], k.Smt), k);
            return k;
        }
        if (op == "Create")
        {
            if (args.Length == 0)
            {
                stack.Add(MakeTable(TableVersion(ZeroIndex, Absent), false, ref st.Mem));
                return true;
            }
            Makes();
            if (callee.Sig.ParameterTypes[0] != "!!0")
            {
                Result(ImmutableSetSource(st, f, pc, types[0], args[0], name));
                return true;
            }
            string empty = TableVersion(ZeroIndex, Absent);
            Val one = Key(args[0]);
            Result(ChangeTable(empty, one, Cond.False, ZeroIndex));
            return true;
        }
        Val self = member ? PopNumber(st) : args[0];
        NumericGuard(st, _s.Not(Smt.NullOf(self)), $"calls {name} {(member ? "on" : "with")} null", f, pc, member ? "System.NullReferenceException" : "System.ArgumentNullException");
        if (st.Path.K == false) return true;
        if (self.Table is not { Region: < 0, Version: var version }) throw new Unsupported(name + " on an unknown collection");
        Val count = TableCount(version);
        if (op is "get_Count" or "get_IsEmpty")
        {
            stack.Add(op == "get_Count" ? _s.Resize(count, 32, false) : _s.FromCond(_s.Not(_s.NonZero(count))));
            return true;
        }
        if (op == "Clear")
        {
            Result(TableVersion(ZeroIndex, Absent));
            return true;
        }
        if (!map && op is not ("Contains" or "Add" or "Remove"))
        {
            string other = ImmutableSetSource(st, f, pc, types[0], args[0], name);
            if (st.Path.K == false) return true;
            Makes();
            if (op is "SetEquals" or "Overlaps" || op.StartsWith("Is", StringComparison.Ordinal))
                stack.Add(_s.FromCond(SetRelation(types[0], op, version, other)));
            else
            {
                string next = CombineSets(types[0], op switch { "Except" => "Difference", "SymmetricExcept" => "SymmetricDifference", _ => op }, version, other);
                FitsInt32(next);
                Result(next);
            }
            return true;
        }
        Val k = Key(member ? args[0] : args[1]);
        if (st.Path.K == false) return true;
        string entry = $"({version} {k.Smt})";
        Cond found = _s.And(_s.NonZero(count), ContainsEntry(entry));
        if (op is "Contains" or "ContainsKey")
        {
            stack.Add(_s.FromCond(found));
            return true;
        }
        if (op == "Remove")
        {
            Makes();
            Result(ChangeTable(version, k, found, null));
            return true;
        }
        if (!map)
        {
            Makes();
            Added(ChangeTable(version, k, found, ZeroIndex));
            return true;
        }
        Slot slot = SlotOf(types[1]);
        Val Value() => ReadTableValue(entry, slot);
        switch (op)
        {
            case "get_Item":
                NumericGuard(st, found, "looks up a missing key", f, pc, "System.Collections.Generic.KeyNotFoundException");
                if (st.Path.K != false) stack.Add(Value());
                return true;
            case "GetValueOrDefault":
                stack.Add(_s.Ite(found, Value(), args.Length == 3 ? args[2] : slot.Kind == 's' ? ZeroScalar(slot) : NullLiteral));
                return true;
            case "TryGetValue" when slot.Kind == 's':
                Store(st, args[1].Ref ?? throw new Unsupported("a collection lookup without an out address"), _s.Ite(found, Value(), ZeroScalar(slot)), slot.Bits / 8, f, pc, slot);
                stack.Add(_s.FromCond(found));
                return true;
            case "Add":
            {
                Makes();
                Val value = TableValue(args[1], slot, st);
                // Adding a pair that is there already changes nothing. The
                // values are compared, so they can't bring their own equality.
                Cond same = Cond.False;
                if (Feasible(_s.And(st.Path, found)))
                {
                    if (slot.Kind == 's' ? slot.Number != NumberKind.Bits || IsStruct(slot) : SharedOf(types[1]) == null || !ReferenceEquality(types[1]))
                        throw new Unsupported("ImmutableDictionary.Add with a key that may be present and a value of type " + TypeShort(types[1]));
                    same = _s.Compare("=", _s.Name($"((_ extract 63 0) {entry})", 64), _s.Resize(value, 64, false));
                }
                NumericGuard(st, _s.Or(_s.Not(found), same), "adds a key that has another value", f, pc, "System.ArgumentException");
                if (st.Path.K == false) return true;
                Added(ChangeTable(version, k, found, value));
                return true;
            }
            case "SetItem":
                Makes();
                Added(ChangeTable(version, k, found, TableValue(args[1], slot, st)));
                return true;
        }
        throw new Unsupported(name);

        void Added(string next)
        {
            FitsInt32(next);
            Result(next);
        }

        // .NET runs out of memory long before Count passes Int32.MaxValue.
        void FitsInt32(string next)
        {
            Val size = TableCount(next);
            st.Path = _s.And(st.Path, _s.Compare("bvule", size, Smt.Const(int.MaxValue, size.Width)));
        }
    }

    // The items of another set, or of a short array or list.
    string ImmutableSetSource(State st, Frame f, int pc, string key, Val source, string name)
    {
        source = HeldValue(st, source);
        if (source.Smt != "span")
        {
            NumericGuard(st, _s.Not(Smt.NullOf(source)), "passes null to " + name, f, pc, "System.ArgumentNullException");
            if (st.Path.K == false) return TableVersion(ZeroIndex, Absent);
        }
        if (source.Table is { Region: < 0 } table)
            return _setRemainders.ContainsKey(table.Version) || _tableCounts.ContainsKey(table.Version) ? table.Version : throw new Unsupported(name + " with an unknown set");
        if (source.Table != null) return HashSetSource(st, f, pc, key, source);
        var (code, length, fn) = SourceItems(st, source, key, name, f, pc);
        if (!ShortReduction(st, length)) throw new Unsupported($"{name} needs a source with a proven length of at most {ExactItems}");
        string result = TableVersion(ZeroIndex, Absent);
        for (ulong i = 0; i < ExactItems; i++)
        {
            Val index = Smt.Const(i, 32);
            Cond present = _s.Compare("bvult", index, length);
            if (present.K == false || present.K == null && Answer(_s.And(st.Path, present), 150) == "unsat") break;
            Val k = TableKey(ItemRead(code, fn, index), key, st);
            _observedKeys.TryAdd((key, k.Smt), k);
            result = JoinTables(present, ChangeTable(result, k, ContainsEntry($"({result} {k.Smt})"), ZeroIndex), result);
        }
        return result;
    }

    // A local that a loop changes can hold any value of its type.
    Val? LoopImmutable(Slot slot, string? name = null)
    {
        if (slot.Type is not { } type || !IsImmutableSequence(type) && !IsImmutableTable(type)) return null;
        name ??= $"loop{_loopValues.Count}_{_havocs++}";
        if (slot.Kind == 'l' && IsImmutableSequence(type)) return AnySequence(type, name, _s.FreshBool(name + "_null"), false, input: false);
        if (slot.Kind != 'D' || !IsImmutableTable(type)) return null;
        var types = FunctionalTypes(type);
        if (types.Any(t => SlotOf(t) is not { Kind: 's' })) throw new Unsupported("a loop changing an immutable collection of " + string.Join(" and ", types.Select(TypeShort)));
        string unknown = LoopDictionary();
        if (types.Length == 1) RegisterSetInput(types[0], unknown);
        else _loopTables.Add((unknown, types[0]));
        return new Val("collection", 0, null) { Table = new(unknown) } with { Null = _s.FreshBool(name + "_null") };
    }

    // Every store in the loop keeps what Add, Remove and the others return.
    // None of them returns null or a default array.
    bool StoresCollections(Frame f, Loop loop, int local)
    {
        if (Instructions(f, annotated: true, forwardSwitches: true) is not { } all) return false;
        var code = all.Where(x => x.Code != ILOpCode.Nop).ToList();
        for (int i = 1; i < code.Count; i++)
            if (code[i].StoresLocal && code[i].Local == local && BlockRules.Inside(code[i].Pc, loop.Header, loop.Exit) &&
                (code[i - 1].Code is not (ILOpCode.Call or ILOpCode.Callvirt) || !ImmutableMember(Called(f.Method, code[i - 1])) ||
                    code.Any(x => x.Target > code[i - 1].Pc && x.Target <= code[i].Pc || x.SwitchTargets?.Any(t => t > code[i - 1].Pc && t <= code[i].Pc) == true))) return false;
        return !AddressTaken(f.Il, f).Any(a => !a.IsArg && a.Index == local && !IsImmutableArray(f.LocalSlots[local].Type));
    }

    readonly List<(string Version, string KeyType)> _loopTables = [];
}
