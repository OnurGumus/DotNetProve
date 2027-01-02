using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

// Length and element at an arbitrary index describe the whole immutable
// list. Keep selects a subsequence for predicates without reindexing it.
sealed record ListV(Val Length, Func<Val, Val> At, Func<Val, Cond>? Keep = null,
    DecimalList? Amounts = null, ListV? ConsTail = null, bool TestsIdentity = false, ListV? MappedFrom = null)
{
    // Number of elements across all rows on a normal traversal. Null
    // checks are separate. Only valid on an unfiltered list of lists.
    public Val? RowTotal { get; init; }
    public (Val Head, ListV Tail, Cond Present)? Prefix { get; init; }
    public (Val Count, Func<Val, Val> At, ListV Tail)? Block { get; init; }
    public (Val Key, bool NonNullElements)? Field { get; init; }
    public IReadOnlyList<ListEntry>? Entries { get; init; }
    public RecordReads? Records { get; init; }
    public bool ContractRows { get; init; }
    public ListV? GroupSource { get; init; }
    public (Func<Val, Val> Size, ListV Source)? GroupSizes { get; init; }
    public bool DirectRecords { get; init; }
    public int[]? CopiedRows { get; init; }
    public Func<Val, Cond>? IsNullAt { get; init; }
    // For System.Collections.Immutable: a function from an index to the
    // bits of an item, and the item's type.
    public (string Fn, string Item)? Raw { get; init; }
}
sealed record DecimalList(string Field, Val Owner)
{
    public string Total => Field + "_sum";
}
sealed record CaseV(Cond Second, Val? First, Val Other)
{
    public Val RequireFirst() => First ?? throw new Unsupported("missing first union payload");
}

sealed partial class Proof
{
    const string ListModule = "Microsoft.FSharp.Collections.ListModule";
    const string ValueOptionType = "Microsoft.FSharp.Core.FSharpValueOption`1";
    const string ResultType = "Microsoft.FSharp.Core.FSharpResult`2";
    static Val ZeroIndex => Smt.Const(0, 32);
    static Val OneIndex => Smt.Const(1, 32);
    static string[] FunctionalTypes(string type) => World.SplitArgs(type[(type.IndexOf('<') + 1)..^1]);

    bool FunctionalBits(string type, Slot slot) =>
        slot.Kind == 's' && !IsStruct(slot) && slot.Number == NumberKind.Bits && slot.Bits <= 64 && !type.EndsWith('*');

    Slot FunctionalScalar(string type, string operation = "functional collection element")
    {
        CheckElementName(type);
        Slot slot = SlotOf(type);
        if (!FunctionalBits(type, slot))
            throw new Unsupported($"{operation} of type {type}");
        return slot;
    }

    Val FunctionalInput(Slot slot, string name, bool required, bool nonNullElements, bool report = true, Val[]? passed = null)
    {
        // Keep the three-character prefix used by InputName, but never
        // share SMT names with the in_ symbols of independent parameters.
        name = report ? "fs_" + name[3..] : "fsResult_" + name[3..];
        var types = FunctionalTypes(slot.RequireType());
        Val Input(string field, string type, Slot? declared = null)
        {
            field = "$2e$" + field;
            if (type == FSharpUnit && SlotOf(type).Kind == 'u') return NullLiteral;
            if (Primitive(type) == "String")
            {
                if (report) _stringInputs.Add(name + field);
                Val id = _s.Fresh(name + field, 32);
                return StringOf(!report && declared?.Nullness == 1 ? _s.Ite(_s.NonZero(id), id, OneIndex) : id);
            }
            if (!report && FSharpUnion(type) == type && Singletons(type) is not null)
                return FreshResult(type, passed, declared) ?? throw new Unsupported("unknown union result");
            Slot s = FunctionalScalar(type);
            int bits = s.Type == "Boolean" ? 1 : s.Bits;
            Val v = _s.Fresh(name + field, bits);
            AssumeTicks(v.Smt, s.Type);
            if (report) _inputs.Add((v.Smt, s, bits));
            return ReadScalar(v, s);
        }
        if (slot.Kind == 'l')
            return SymbolicList(slot, name, input: true, required, nonNullElements);
        if (slot.Kind == 'p')
        {
            var value = Input("Value", types[0], slot.Cases?.Other);
            var nil = report ? NullInput(name) : _s.FreshBool(name + "_null");
            var id = _s.Fresh("optionId_" + name, 32);
            _s.Defs.Append($"(assert (= {nil.Smt} (= {id.Smt} (_ bv0 32))))\n");
            var payload = types[0] == FSharpUnit && value.IsNullLiteral ? Smt.Const(0, 8)
                : value.Obj != null ? new Val(value.Smt, 32, value.K)
                : value.Span?.Id ?? _s.Resize(value, FunctionalScalar(types[0]).Bits, false);
            AssumeOptionInput(id, types[0], payload, result: !report);
            return new Val("option", 0, null, Null: nil) { Option = new(id, value) };
        }

        Val Arm(string arm, string type, Slot? declared)
        {
            try
            {
                // Parameters use CaseInput for nested arms. A contract call
                // instead needs a fresh result with the checked return annotations.
                if (!report && OpenName(type) is ListType or OptionType or ValueOptionType)
                {
                    var part = declared ?? SlotOf(type);
                    string symbol = name + "$2e$" + arm;
                    return part.Kind == 'l' ? SymbolicList(part, symbol, input: false,
                        required: part.Nullness == 1, nonNullElements: part.NonNullElements)
                        : FunctionalInput(part, symbol, false, false, report: false, passed: passed);
                }
                if (!report && ReferenceTuple(type))
                {
                    var parts = FunctionalTypes(type);
                    // Each component has its own value and may itself be a
                    // wrapper. Only the tuple's nullness is checked at return.
                    var items = parts.Select((t, i) => Arm(arm + "Item" + i, t, null));
                    Cond? nil = declared?.Nullness == 1 ? null : _s.FreshBool(name + arm + "_null");
                    return new Val("pair", 0, null, Null: nil) { Items = TupleItems(items) };
                }
                if (!report && RecordState(type) && CasePayload(type).Kind == 'o')
                    return FreshResult(type, passed, declared) ?? throw new Unsupported("unknown record result");
                return Input(arm, type, declared);
            }
            catch (Unsupported e) { throw new Unsupported($"{arm} payload of type {type}: {e.Message}"); }
        }
        if (!report && slot.Kind == 'P') return Arm("Tuple", slot.RequireType(), slot);
        Cond second = _s.NonZero(Input("Tag", "Boolean"));
        return types.Length == 1
            ? Case(second, null, Input("Value", types[0], slot.Cases?.Other))
            : Case(second, Arm("Ok", types[0], slot.Cases?.First), Arm("Error", types[1], slot.Cases?.Other));
    }

    const string RowIdentityOnly = "only reference identity is available for a contracted row element";
    readonly HashSet<string> _rowIdentities = [];

    Val SymbolicList(Slot slot, string name, bool input, bool required, bool nonNullElements = false)
    {
        string item = FunctionalTypes(slot.RequireType())[0];
        Val length = _s.Fresh(name + "$2e$Length", 32);
        if (input) _inputs.Add((length.Smt, SlotOf("Int32"), 32));
        _s.Defs.Append($"(assert (bvsge {length.Smt} (_ bv0 32)))\n");
        Val ElementId(Val i, bool nonNull)
        {
            Val id = _s.Name($"({name}_at {i.Smt})", 32);
            // Returned elements can also refer to objects allocated by
            // the caller. Exclude only zero, preserving every other ID.
            return nonNull ? _s.Ite(_s.NonZero(id), id, OneIndex) : id;
        }
        // Give each row a stable length and null flag. Only the checked
        // postconditions relate those functions to the caller's arguments.
        if (!input && IsFSharpList(item))
        {
            _s.Defs.Append($"(declare-fun {name}_size ((_ BitVec 32)) (_ BitVec 31))\n" +
                $"(declare-fun {name}_nil ((_ BitVec 32)) Bool)\n");
            // One function per result. Equal positions give equal IDs,
            // including zero for null. Different positions may alias.
            var element = FunctionalTypes(item)[0];
            string ids = name + "_member";
            Val Row(Val i)
            {
                var size = _s.Name($"((_ zero_extend 1) ({name}_size {i.Smt}))", 32);
                var nil = _s.Name($"({name}_nil {i.Smt})");
                Val Member(Val j)
                {
                    if (!ReferenceListElement(element) || _indices.Count != 0 || _machine != null || _deterministic)
                        throw new Unsupported("reading members of a contracted inner list");
                    CheckElementName(element);
                    if (_rowIdentities.Add(ids))
                        _s.Defs.Append($"(declare-fun {ids} ((_ BitVec 32) (_ BitVec 32)) (_ BitVec 32))\n");
                    var id = _s.Name($"({ids} {i.Smt} {j.Smt})", 32);
                    return new(id.Smt, 0, null, Null: _s.Compare("=", id, ZeroIndex),
                        Obj: new([], RowIdentityOnly, element, IdentityOnly: true));
                }
                return ListValue(new(size, Member)) with { Null = nil };
            }
            // A row count and a row length are nonnegative Int32s. Keep
            // their sum independent of the input until an Ensures relates
            // them. A model of the abstract sum alone cannot refute.
            var total = _s.Fresh(name + "_total", 62);
            _sumTotals.Add(total.Smt);
            var sum = _s.Ite(_s.NonZero(length), _s.Resize(total, 64, false), Smt.Const(0, 64));
            return ListValue(new(length, Row) { RowTotal = sum, ContractRows = true })
                with { Null = required ? null : _s.FreshBool(name + "_null") };
        }
        if (Primitive(item) == "String")
        {
            CheckElementName(item);
            StringFns();
            _s.Defs.Append($"(declare-fun {name}_at ((_ BitVec 32)) (_ BitVec 32))\n");
            // Without nullable annotations an F# string input can be null.
            Val Text(Val i) => StringOf(ElementId(i, input ? slot.NonNullElements : nonNullElements));
            var list = new ListV(length, Text);
            if (input) _listInputs[name] = (list, item);
            return ListValue(list) with { Null = required ? null : input ? NullInput(name) : _s.FreshBool(name + "_null") };
        }
        if (!ReferenceListElement(item))
        {
            // Supported elements need their declarations before a quantified
            // read. If the input layout is unsupported, length and emptiness
            // are still exact. Never supply a dummy value for an element.
            CheckElementName(item);
            int before = _s.Defs.Length;
            Func<Val, Val> reader;
            try { reader = ListElement(item, name, nonNullElements); }
            catch (Unsupported e) when (input && _s.Defs.Length == before)
            {
                reader = _ => throw new Unsupported(e.Message);
            }
            var list = new ListV(length, reader);
            if (input) _listInputs[name] = (list, item);
            return ListValue(list) with { Null = required ? null : input ? NullInput(name) : _s.NonZero(_s.Fresh(name + "_null", 1)) };
        }
        if (!input && !ImmutableGraph(item))
            throw new Unsupported("a contracted list result with mutable records");
        var reads = input && slot.NonNullElements ? new RecordReads(item) : null;
        _s.Defs.Append($"(declare-fun {name}_at ((_ BitVec 32)) (_ BitVec 32))\n");
        Val At(Val i)
        {
            Val raw = ElementId(i, !input && nonNullElements);
            // A fresh wrapper may reference a caller allocation. The pool
            // only supplies pre-call children. Length alone is still safe.
            if (!input && !NumbersOnly(item))
                throw new Unsupported("a contracted list result with reference fields");
            Val record = RecordAt(raw, item, $"{name} {i.Smt}", input ? Cond.True : Cond.False, slot.NonNullElements);
            if (input) NoteListRead(name, "", item, length, i, record);
            reads?.Observe(i, record);
            return record;
        }
        return ListValue(new(length, At) { Records = reads, DirectRecords = reads != null }) with
            { Null = required ? null : input ? NullInput(name) : _s.NonZero(_s.Fresh(name + "_null", 1)) };
    }

    static Val Case(Cond second, Val? first, Val other) => new Val("case", 0, null) { Case = new(second, first, other) };

    // The inactive arm of a local Result holds default(T). A reference
    // needs only null here, not a packed field layout for the entire value.
    Val CaseZero(string type) => SlotOf(type).Kind switch
    {
        'u' or 'p' or 'l' or 'P' => NullLiteral,
        _ when ReferenceTuple(type) || FSharpUnion(type) == type && Singletons(type) is not null => NullLiteral,
        'V' when OpenName(type) == ValueOptionType => DefaultCase(type),
        _ => CasePayload(type) is { Kind: 's' } scalar ? ZeroScalar(scalar) : NullLiteral
    };

    Val ListDefault(string type) => SlotOf(type) is { Kind: 's' } scalar ? ZeroScalar(scalar) : NullLiteral;

    Val DefaultCase(string type)
    {
        var types = FunctionalTypes(type);
        return Case(Cond.False, types.Length == 1 ? null : CaseZero(types[0]),
            CaseZero(types[^1]));
    }

    Val JoinCases(Cond c, CaseV a, CaseV b)
        => Case(_s.Or(_s.And(c, a.Second), _s.And(_s.Not(c), b.Second)),
            a.First == null ? null : _s.Ite(c, a.First, b.RequireFirst()), _s.Ite(c, a.Other, b.Other));

    static Val ListValue(ListV list, ImmutableStack<Val>? items = null)
        => new Val("list", 0, null) { List = list, Items = items };

    static ListV Indexed(ListV? list) => list is { Keep: null } ? list
        : throw new Unsupported("indexing a filtered or unknown list");

    Val JoinLists(Cond c, ListV a, ListV b)
    {
        Indexed(a);
        Indexed(b);
        return ListValue(JoinListViews(c, a, b));
    }

    // Inside a quantified read the selected string depends on the index.
    // Select an existing identity (or an interned literal) under that
    // binder. Never give a computed string a single ID for all indices.
    Val SelectListItem(Cond left, Val x, Val y)
    {
        bool Known(Val item) => item.Smt == "string" && item.Span is { } text &&
            (text.Id != null || _texts.ContainsKey(text.Mem));
        if (left.K == null && _indices.Count != 0 && Known(x) && Known(y) &&
            StringIdOf(x) is { } a && StringIdOf(y) is { } b)
            return StringOf(_s.Ite(left, a, b));
        return _s.Ite(left, x, y);
    }

    ListV Prepend(Val length, Val head, ListV tail, Cond present)
    {
        Val At(Val i)
        {
            var first = _s.And(present, _s.Not(_s.NonZero(i)));
            if (first.K == true || tail.Length.K == 0 && present.K == true) return head;
            var index = _s.Binary("bvsub", i, _s.FromCond(present));
            return SelectListItem(first, head, tail.At(index));
        }
        Val? sum = null;
        if (head.List is { Keep: null } row && tail.Keep == null &&
            (tail.Length.K == 0 ? Smt.Const(0, 64) : tail.RowTotal) is { } rest)
            sum = _s.Binary("bvadd", rest, _s.Resize(_s.Ite(present, row.Length, ZeroIndex), 64, false));
        return new(length, At, ConsTail: present.K == true && tail.Amounts != null ? tail : null)
            { Prefix = (head, tail, present), RowTotal = sum };
    }

    ListV JoinListViews(Cond c, ListV a, ListV b)
    {
        if (ReferenceEquals(a, b)) return a;
        if (a.Raw is { } left0 && b.Raw is { } right0 && left0.Item == right0.Item) return JoinItemFunctions(c, a, b);
        if (a.Raw != null || b.Raw != null) throw new Unsupported("an immutable collection meets another list");
        // An optional cons has one shared tail. Select the offset before
        // reading it, otherwise each join doubles the earlier reads.
        var length = _s.Ite(c, a.Length, b.Length);
        if (a.Prefix is { } x && ReferenceEquals(x.Tail, b))
            return Prepend(length, x.Head, b, _s.And(c, x.Present));
        if (b.Prefix is { } y && ReferenceEquals(y.Tail, a))
            return Prepend(length, y.Head, a, _s.And(_s.Not(c), y.Present));
        // Select the number of elements yielded before reading the
        // shared tail, just as for an optional single element above.
        if (a.Block is { } leftBlock && ReferenceEquals(leftBlock.Tail, b))
            return PrependBlock(length, _s.Ite(c, leftBlock.Count, ZeroIndex), leftBlock.At, b);
        if (b.Block is { } rightBlock && ReferenceEquals(rightBlock.Tail, a))
            return PrependBlock(length, _s.Ite(c, ZeroIndex, rightBlock.Count), rightBlock.At, a);
        if (a.Block is { } p && b.Block is { } q && ReferenceEquals(p.Tail, q.Tail))
            return PrependBlock(length, _s.Ite(c, p.Count, q.Count), i => SelectListItem(c, p.At(i), q.At(i)), p.Tail);
        RecordReads? reads = null;
        if (a.Records is { } left && b.Records is { } right && left.Type == right.Type)
        {
            // Only observations from the chosen list constrain a later filter.
            if (ReferenceEquals(left, right)) reads = left;
            else
            {
                reads = new(left.Type);
                var other = _s.Not(c);
                left.Subscribe((i, x, present) => reads.Observe(i, x, _s.And(c, present)));
                right.Subscribe((i, x, present) => reads.Observe(i, x, _s.And(other, present)));
            }
        }
        return new(length, i => SelectListItem(c, a.At(i), b.At(i))) { Records = reads };
    }

    // Tags must agree. An inactive arm can contain arbitrary storage, even
    // an invalid reference, and contributes nothing to the comparison.
    Cond SameCase(CaseV x, CaseV y, string[] types, Func<Val, Val, string, Cond, Cond> same)
    {
        if (types.Length != (x.First == null ? 1 : 2) || (x.First == null) != (y.First == null))
            throw new Unsupported("unknown result or value option equality type");
        Cond first = _s.And(_s.Not(x.Second), _s.Not(y.Second));
        if (first.K != false && x.First != null)
            first = _s.And(first, same(x.First, y.RequireFirst(), types[0], first));
        Cond second = _s.And(x.Second, y.Second);
        return second.K == false ? first : _s.Or(first, _s.And(second, same(x.Other, y.Other, types[^1], second)));
    }

    Cond FunctionalEqual(Val a, Val b, string[] payloadTypes, State st, Frame f)
    {
        // A struct and an integer can have identical solver representations.
        // Follow the closed type down to each leaf before comparing its bits.
        Cond Same(Val x, Val y, string type)
        {
            if (x.IsNullLiteral || y.IsNullLiteral)
                return _s.And(Smt.NullOf(x), Smt.NullOf(y));
            if (OpenName(type) is OptionType or ValueOptionType or ResultType or ListType)
                return FunctionalEqual(x, y, FunctionalTypes(type), st, f);
            if (ReferenceTuple(type) && FunctionalTypes(type) is { } itemTypes
                && x is { Smt: "pair", Items: { } left } && y is { Smt: "pair", Items: { } right })
            {
                var nil = _s.And(Smt.NullOf(x), Smt.NullOf(y));
                var live = _s.And(_s.NonZero(x), _s.NonZero(y));
                var parts = left.Zip(right, itemTypes).Aggregate(Cond.True, (all, item) => _s.And(all, Same(item.First, item.Second, item.Third)));
                return _s.Or(nil, _s.And(live, parts));
            }
            if (Primitive(type) == "String")
            {
                CheckElementName(type);
                return StringsEqual(x, y, st.Mem, st.Path);
            }
            if (SingletonUnion(type) && ObjectId(x) is { } aId && ObjectId(y) is { } bId)
                return _s.Compare("=", aId, bId);
            FunctionalScalar(type, "structural equality");
            if (x.Width <= 0 || x.Width != y.Width || x.Number != NumberKind.Bits || y.Number != NumberKind.Bits)
                throw new Unsupported("structural equality of non-integral elements");
            return _s.Compare("=", x, y);
        }
        if (a.IsNullLiteral || b.IsNullLiteral)
            return _s.And(Smt.NullOf(a), Smt.NullOf(b));
        if (a.Case is { } x && b.Case is { } y)
            return SameCase(x, y, payloadTypes, (u, v, type, _) => Same(u, v, type));
        Cond bothNull = _s.And(Smt.NullOf(a), Smt.NullOf(b));
        Cond both = _s.And(_s.NonZero(a), _s.NonZero(b));
        Cond equal;
        if (a.Choice is { } leftChoice && b.Choice is { } rightChoice && leftChoice.Type == rightChoice.Type)
        {
            var types = FunctionalTypes(leftChoice.Type);
            equal = _s.Compare("=", leftChoice.Tag, rightChoice.Tag);
            for (int i = 0; i < types.Length && equal.K != false; i++)
            {
                Cond active = _s.Compare("=", leftChoice.Tag, Smt.Const((ulong)i, 32));
                if (active.K == false) continue;
                Val left = leftChoice.Payloads[i], right = rightChoice.Payloads[i];
                Cond same = left.IsNullLiteral || right.IsNullLiteral ? _s.And(Smt.NullOf(left), Smt.NullOf(right))
                    : IsChoiceType(types[i]) ? FunctionalEqual(left, right, FunctionalTypes(types[i]), st, f)
                    : RecordState(types[i]) ? ChoiceRecordEqual(left, right, types[i], st)
                    : Same(left, right, types[i]);
                equal = _s.And(equal, _s.Or(_s.Not(active), same));
            }
        }
        else if (payloadTypes.Length != 1)
            throw new Unsupported("unknown option or list equality type");
        else if (a.Some != null && b.Some != null)
            equal = Same(a.Some, b.Some, payloadTypes[0]);
        else
        {
            ListV left = Indexed(a.List), right = Indexed(b.List);
            Cond lengths = _s.Compare("=", left.Length, right.Length);
            equal = _s.And(lengths, Quantify(ZeroIndex, left.Length, st, f, false, false,
                (i, _) => Same(left.At(i), right.At(i), payloadTypes[0])));
        }
        return _s.Or(bothNull, _s.And(both, equal));
    }

    // A captured let mutable is a stable reference to a shared cell.
    // Keep its contents in path memory, so updates from either side of
    // a branch (or from inside a closure) reach every reader of the cell.
    const string CellType = "Microsoft.FSharp.Core.FSharpRef`1";
    Val NewCell(State st, string type, Val initial, Frame f, int pc)
    {
        Slot item = SlotOf(type) is { Kind: 'r', Type: not null } && IsSealed(type) && RecordState(type)
            ? new Slot(0, 32, false, 'o') { Type = type } : FunctionalScalar(type);
        int size = item.Bits / 8;
        var layout = new Layout(CellType + "<" + type + ">", size, false, [("contents", 0, item)]);
        var at = new RefV(_regions.Count, Smt.Const(0, 64));
        _regions.Add(new($"cell at {Where(f.Method, pc)}", Smt.Const((ulong)size, 64),
            IsObject: true, Logical: true, Fields: layout, Exact: true));
        st.Mem = st.Mem.SetItem(at.Mem, ZeroMem());
        WriteCell(st, at, item, initial, f, pc);
        return new("cell", 0, null, Ref: at);
    }

    void WriteCell(State st, RefV at, Slot item, Val value, Frame f, int pc)
    {
        if (item.Kind == 'o')
        {
            foreach (int region in ObjectRegions(value)) _escaped.Add(region);
            value = ObjectId(value) ?? throw new Unsupported("a cell holding an unknown object");
        }
        else value = StoreTo(value, item);
        Store(st, at, value, item.Bits / 8, f, pc, item);
    }

    // Debug builds can keep the generic comparison in a named predicate
    // even when its caller instantiated it at int. Only lower that concrete
    // instantiation, since other types can supply their own comparison.
    static string? GenericComparison(Callee call)
    {
        const string owner = "Microsoft.FSharp.Core.LanguagePrimitives/HashCompare::";
        const string signature = "(!!0,!!0)Boolean`1";
        if (call.HasThis || !FSharpMember(call)) return null;
        return call.Key switch
        {
            owner + "GenericGreaterThanIntrinsic" + signature => "bvsgt",
            owner + "GenericLessThanIntrinsic" + signature => "bvslt",
            owner + "GenericGreaterOrEqualIntrinsic" + signature => "bvsge",
            owner + "GenericLessOrEqualIntrinsic" + signature => "bvsle",
            owner + "GenericEqualityIntrinsic" + signature => "=",
            _ => null
        };
    }

    // All three operations preserve element identity. Take and truncate
    // copy a prefix, while skip returns a suffix of the original list.
    void ListSlice(string op, string element, State st, Frame f, int pc)
    {
        Val source = PopNumber(st), n = PopNumber(st);
        Cond positive = _s.Compare("bvsgt", n, ZeroIndex);
        if (op == "Take")
            NumericGuard(st, _s.Compare("bvsge", n, ZeroIndex), "List.take with a negative count", f, pc,
                "System.ArgumentException");
        if (st.Path.K == false) return;
        // A nonpositive count does not dereference the source, even
        // for a null passed via Unchecked.defaultof.
        Cond nil = Smt.NullOf(source);
        NumericGuard(st, _s.Not(_s.And(positive, nil)), "reads a null list", f, pc, "System.NullReferenceException");
        if (st.Path.K == false) return;
        if (positive.K == false || nil.K == true)
        {
            st.Stack.Add(op == "Skip" ? source :
                ListValue(new(ZeroIndex, _ => ListDefault(element)), ImmutableStack<Val>.Empty));
            return;
        }
        var xs = Indexed(source.List);
        Val count = _s.Ite(positive, n, ZeroIndex);
        Cond fits = _s.Compare("bvule", count, xs.Length);
        if (op == "Skip")
        {
            NumericGuard(st, fits, "List.skip past the end of a list", f, pc, "System.ArgumentOutOfRangeException");
            Val Index(Val i) => _s.Binary("bvadd", count, i);
            st.Stack.Add(ListValue(new(_s.Binary("bvsub", xs.Length, count), i => xs.At(Index(i)))
                { IsNullAt = i => ListElementNull(xs, Index(i)) }) with { Null = source.Null });
            return;
        }
        if (op == "Take")
            NumericGuard(st, fits, "List.take past the end of a list", f, pc, "System.InvalidOperationException");
        else count = _s.Ite(fits, count, xs.Length);
        // Truncate reuses empty and singleton inputs. Take copies even
        // a singleton when the count is one.
        Cond free = _s.Not(positive);
        if (op == "Truncate") free = _s.Or(free, _s.Compare("bvule", xs.Length, OneIndex));
        Allocates(st, "calls " + ListModule + "::" + op, f, pc, free);
        st.Stack.Add(ListValue(new(count, xs.At) { IsNullAt = i => ListElementNull(xs, i) }));
    }

    bool FunctionalMember(Callee callee, string[] typeArgs, string[] methodArgs, State st, Frame f, int pc)
    {
        string key = Short(callee.Key);
        var stack = st.Stack;
        Val Pop() { var v = stack[^1]; stack.RemoveAt(stack.Count - 1); return v; }
        Val Receiver()
        {
            Val v = Pop();
            return v.Held is { } h ? h.IsArg ? st.Args[h.Index] : st.Locals[h.Index] : v;
        }
        void Guard(Cond ok, string message, string? exception = null)
        {
            if (ok.K != true) NumericGuard(st, ok, message, f, pc, exception);
        }
        void PushBool(Cond c) => stack.Add(_s.FromCond(c));
        if (callee.HasThis && callee.Key is CellType + "::get_contents()!0" or CellType + "::set_contents(!0)Void"
            && FSharpMember(callee) && typeArgs is [var cellItem])
        {
            Val? value = key == CellType + "::set_contents" ? Pop() : null;
            Val cell = Pop();
            if (cell.Ref is not { Offset.K: 0 } at || _regions[at.Mem].Fields is not { } layout
                || layout.Type != CellType + "<" + cellItem + ">" || Smt.NullOf(cell).K != false)
                throw new Unsupported("an unknown F# reference cell");
            Slot slot = layout.Fields[0].Slot;
            if (value != null) WriteCell(st, at, slot, value, f, pc);
            else stack.Add(slot.Kind == 'o' ? FieldObject(st, at, cellItem, Where(f.Method, pc)) : Load(st, at, slot, f, pc));
            return true;
        }
        if (!callee.HasThis && callee.Key == SameReferencesInGroups && methodArgs is [var elementType])
        {
            if (_indices.Count != 0) throw new Unsupported("nested collection predicates");
            if (f.NoAlloc) throw new Unsupported("allocation in SameReferencesInGroups");
            CheckElementName(elementType);
            if (!ReferenceListElement(elementType) || _valueInputs)
                throw new Unsupported("SameReferencesInGroups needs reference record identities");
            Val groups = Pop(), source = Pop();
            PushBool(ReferencePartition(st, source, groups));
            return true;
        }
        if (!callee.HasThis && callee.Key == IsSubsequenceOf)
        {
            if (_indices.Count != 0) throw new Unsupported("nested collection predicates");
            if (f.NoAlloc) throw new Unsupported("allocation in IsSubsequenceOf");
            CheckFilterEquality(methodArgs[0], "IsSubsequenceOf");
            Val result = Pop(), required = Pop();
            Guard(_s.Not(Smt.NullOf(required)), "IsSubsequenceOf with a null required list");
            Guard(_s.Not(Smt.NullOf(result)), "IsSubsequenceOf with a null result");
            if (st.Path.K != false)
                PushBool(Subsequence(required.List ?? throw new Unsupported("unknown required list"),
                    result.List ?? throw new Unsupported("unknown result list"), st, f));
            return true;
        }
        if (ListTransformation(callee, methodArgs, st, f, pc) || TryListComparison(callee, methodArgs, st, f, pc) ||
            TryCollectionQuantifier(callee, st, f, pc)) return true;
        if (CompareTimeValues(callee, methodArgs, st, f, pc)) return true;
        if (CompareStrings(callee, methodArgs, st, f)) return true;
        if (methodArgs is ["Int32"] && GenericComparison(callee) is string comparison)
        {
            CheckElementName(methodArgs[0]);
            Val right = Pop(), left = Pop();
            PushBool(_s.Compare(comparison, left, right));
            return true;
        }
        if (methodArgs is [var tuple] && ReferenceTuple(tuple) && GenericComparison(callee) is string order)
        {
            Val right = Pop(), left = Pop();
            // The generic comparison boxes each item.
            if (Allocates(st, "calls " + key, f, pc)) st.Path = Cond.False;
            else PushBool(CompareTuples(order, left, right, FunctionalTypes(tuple), st.Path));
            return true;
        }
        if (key == "Microsoft.FSharp.Core.LanguagePrimitives::get_GenericEqualityComparer" && callee.ReferencedAssembly == "FSharp.Core")
        {
            stack.Add(new("generic equality", 0, null));
            return true;
        }
        if (methodArgs is [var mapType] && OpenName(mapType) == MapType && GenericComparison(callee) == "=")
        {
            Val b = Pop(), a = Pop();
            if (Allocates(st, "calls " + key, f, pc))
                st.Path = Cond.False;
            else
                PushBool(MapEqual(a, b, FunctionalTypes(mapType), st, f));
            return true;
        }
        bool withComparer = _machine != null && callee.Key ==
            "Microsoft.FSharp.Core.LanguagePrimitives/HashCompare::GenericEqualityWithComparerIntrinsic(System.Collections.IEqualityComparer,!!0,!!0)Boolean`1";
        if ((withComparer || key.EndsWith("::GenericEqualityIntrinsic", StringComparison.Ordinal)) &&
            methodArgs.Length == 1 && TrySlotOf(methodArgs[0])?.Kind is 'l' or 'p' or 'V' or 'J' &&
            callee.ReferencedAssembly == "FSharp.Core")
        {
            Val b = Pop(), a = Pop();
            if (withComparer && Pop().Smt != "generic equality") throw new Unsupported("custom structural comparer");
            PushBool(FunctionalEqual(a, b, FunctionalTypes(methodArgs[0]), st, f));
            return true;
        }
        int sep = key.IndexOf("::", StringComparison.Ordinal);
        if (sep < 0) return false;
        string owner = key[..sep], op = key[(sep + 2)..];
        // Debug builds can retain the FSharp.Core helpers that Release
        // lowers to a null check or a read of the union tag.
        if (callee.ReferencedAssembly == "FSharp.Core" && callee.Sig.ParameterTypes.Length == 1
            && callee.Sig.ReturnType == "Boolean" && !callee.HasThis)
        {
            if (owner == "Microsoft.FSharp.Core.OptionModule" && op is "IsSome" or "IsNone"
                || owner == OptionType && op is "get_IsSome" or "get_IsNone")
            {
                Cond empty = Smt.NullOf(Pop());
                PushBool(op is "IsNone" or "get_IsNone" ? empty : _s.Not(empty));
                return true;
            }
            if (owner == "Microsoft.FSharp.Core.ValueOption" && op is "IsSome" or "IsNone"
                || owner == "Microsoft.FSharp.Core.ResultModule" && op is "IsOk" or "IsError")
            {
                var value = Pop().Case ?? throw new Unsupported("an unknown result or value option");
                PushBool(op is "IsSome" or "IsError" ? value.Second : _s.Not(value.Second));
                return true;
            }
        }
        if (key == "Microsoft.FSharp.Core.Operators::op_Append") (owner, op) = (ListModule, "Append");
        bool choice = owner.StartsWith(ChoicePrefix, StringComparison.Ordinal);
        if (!choice && owner is not (OptionType or ValueOptionType or ResultType or ListType or ListModule)) return false;
        if (callee.ReferencedAssembly != "FSharp.Core" || choice && !FSharpMember(callee))
            throw new Unsupported("unrecognized functional member " + key);
        if (op == "Equals" && callee.Sig.ParameterTypes.Length == 2)
        {
            if (Pop().Smt != "generic equality") throw new Unsupported("custom structural comparer");
            Val other = Pop(), receiver = Receiver();
            Guard(_s.Not(Smt.NullOf(receiver)), "calls Equals of null");
            PushBool(FunctionalEqual(receiver, other, typeArgs, st, f));
            return true;
        }
        if (choice)
        {
            ChoiceMember(callee, owner, op, typeArgs, st, f, pc);
            return true;
        }
        if (owner == OptionType)
        {
            if (op == "Some")
            {
                Allocates(st, "calls " + key, f, pc);
                stack.Add(NewOption(Pop()));
            }
            else if (op == "get_None") stack.Add(NullLiteral);
            else if (op == "get_Value")
            {
                Val option = Pop();
                Guard(_s.Not(Smt.NullOf(option)), "reads the value of None");
                if (option.Some != null) stack.Add(option.Some);
                else if (st.Path.K != false) throw new Unsupported("an unknown option");
            }
            else throw new Unsupported("option member " + op);
            return true;
        }
        if (owner is ValueOptionType or ResultType)
        {
            Val ZeroAt(int i)
            {
                try { return CaseZero(typeArgs[i]); }
                catch (Unsupported e) when (owner == ResultType)
                {
                    throw new Unsupported($"{(i == 0 ? "Ok" : "Error")} payload of type {typeArgs[i]}: {e.Message}");
                }
            }
            if (BodyEdit(f.Method, pc) is { SwapResult: true })
                op = op == "NewOk" ? "NewError" : "NewOk";
            switch (op)
            {
                case "NewOk": stack.Add(Case(Cond.False, Pop(), ZeroAt(1))); break;
                case "NewError": stack.Add(Case(Cond.True, ZeroAt(0), Pop())); break;
                case "NewValueSome": stack.Add(Case(Cond.True, null, Pop())); break;
                case "get_ValueNone": stack.Add(Case(Cond.False, null, ZeroAt(0))); break;
                default:
                    var v = Receiver().Case ?? throw new Unsupported("an unknown result or value option");
                    switch (op)
                    {
                        case "get_Tag": case "get_IsValueSome": case "get_IsError": PushBool(v.Second); break;
                        case "get_IsOk": case "get_IsValueNone": PushBool(_s.Not(v.Second)); break;
                        case "get_Value":
                            Guard(v.Second, "reads the value of ValueNone");
                            stack.Add(v.Other); break;
                        case "get_Item": case "get_ErrorValue": stack.Add(_s.Ite(v.Second, v.Other, ZeroAt(typeArgs.Length - 1))); break;
                        case "get_ResultValue": stack.Add(_s.Ite(v.Second, ZeroAt(0), v.RequireFirst())); break;
                        default: throw new Unsupported("functional union member " + op);
                    }
                    break;
            }
            return true;
        }
        Val Length(Val x, Val y)
        {
            Val size = _s.Binary("bvadd", x, y);
            Guard(_s.Compare("bvsge", size, ZeroIndex), "list exceeds Int32 length");
            return size;
        }
        ListV? ReadList(Val value)
        {
            Guard(_s.Not(Smt.NullOf(value)), "reads a null list", "System.NullReferenceException");
            if (st.Path.K == false) return null;
            if (op is "Reverse" or "Append" && value.List is { Keep: not null } filtered)
            {
                if (f.NoAlloc) throw new Unsupported("allocation on a filtered list");
                return filtered;
            }
            return Indexed(value.List);
        }
        if (op is "Take" or "Skip" or "Truncate" && FSharpMember(callee) && !callee.HasThis &&
            callee.Key == ListModule + "::" + op + "(Int32," + ListType + "<!!0>)" + ListType + "<!!0>`1" &&
            methodArgs is [var sliceElement])
            ListSlice(op, sliceElement, st, f, pc);
        else if (op is "get_Empty" or "Empty")
        {
            string elem = (owner == ListModule ? methodArgs : typeArgs)[0];
            stack.Add(ListValue(new(ZeroIndex, _ => ListDefault(elem)), ImmutableStack<Val>.Empty));
        }
        else if (op == "Cons")
        {
            Allocates(st, "calls " + key, f, pc);
            Val tail = Pop(), head = Pop();
            var xs = ReadList(tail);
            if (xs == null) return true;
            stack.Add(ListValue(Prepend(Length(xs.Length, OneIndex), head, xs, Cond.True), tail.Items?.Push(head)));
        }
        else if (op == "Append")
        {
            var ys = ReadList(Pop());
            if (ys == null) return true;
            var xs = ReadList(Pop());
            if (xs == null) return true;
            if (f.NoAlloc)
                Allocates(st, "calls " + key, f, pc, _s.Not(_s.And(_s.NonZero(xs.Length), _s.NonZero(ys.Length))));
            bool filtered = xs.Keep != null || ys.Keep != null;
            // The backing length may exceed the number of retained values.
            // Only join index spaces when their sum is representable.
            if (filtered && Feasible(_s.And(st.Path, _s.Compare("bvslt", _s.Binary("bvadd", xs.Length, ys.Length), ZeroIndex))))
                throw new Unsupported("combined filtered source lengths may exceed Int32");
            Cond Left(Val i) => _s.Compare("bvult", i, xs.Length);
            Val RightIndex(Val i) => _s.Binary("bvsub", i, xs.Length);
            Cond Keep(Val i) => _s.Or(SelectedAt(xs, i), _s.And(_s.Not(Left(i)), SelectedAt(ys, RightIndex(i))));
            stack.Add(ListValue(new(Length(xs.Length, ys.Length), i =>
                SelectListItem(Left(i), xs.At(i), ys.At(RightIndex(i))), filtered ? Keep : null)
                { IsNullAt = i => _s.Or(_s.And(Left(i), ListElementNull(xs, i)),
                    _s.And(_s.Not(Left(i)), ListElementNull(ys, RightIndex(i)))) }));
        }
        else
        {
            if (op is not ("get_Head" or "Head" or "TryHead" or "get_Tail" or "Tail" or "get_TailOrNull" or "get_HeadOrDefault"
                or "Reverse" or "get_Length" or "Length" or "IsEmpty" or "get_IsEmpty" or "get_Item" or "Item"
                or "TryItem" or "Last" or "TryLast" or "ExactlyOne" or "TryExactlyOne"))
                throw new Unsupported("list member " + op);
            Val? index = op == "get_Item" ? Pop() : null;
            var xs = ReadList(Pop());
            if (xs == null) return true;
            Cond nonempty = _s.NonZero(xs.Length);
            Val Last() => _s.Binary("bvsub", xs.Length, OneIndex);
            const string argument = "System.ArgumentException";
            string emptyException = owner == ListType ? "System.InvalidOperationException" : argument;
            switch (op)
            {
                case "Length": case "get_Length": stack.Add(xs.Length); break;
                case "IsEmpty": case "get_IsEmpty": PushBool(_s.Not(nonempty)); break;
                case "Reverse":
                    if (f.NoAlloc)
                        Allocates(st, "calls " + key, f, pc, _s.Compare("bvule", xs.Length, OneIndex));
                    Val Mirror(Val i) => _s.Binary("bvsub", Last(), i);
                    stack.Add(ListValue(new(xs.Length, i => xs.At(Mirror(i)),
                        xs.Keep == null ? null : i => xs.Keep(Mirror(i)))));
                    break;
                case "Item": case "get_Item":
                    index ??= Pop();
                    Guard(_s.Compare("bvult", index, xs.Length), "indexes a list out of range", argument);
                    if (st.Path.K != false) stack.Add(xs.At(index));
                    break;
                case "Last":
                    Guard(nonempty, "takes the last element of an empty list", argument);
                    if (st.Path.K != false) stack.Add(xs.At(Last()));
                    break;
                case "ExactlyOne":
                    Guard(_s.Compare("=", xs.Length, OneIndex), "List.exactlyOne needs a singleton list", argument);
                    if (st.Path.K != false) stack.Add(xs.At(ZeroIndex));
                    break;
                case "TryHead": case "TryLast": case "TryItem": case "TryExactlyOne":
                    index = op == "TryItem" ? Pop() : op == "TryLast" ? Last() : ZeroIndex;
                    // The unsigned comparison also rejects negative indices.
                    // Presence is independent of the payload, including Some null.
                    Cond absent = _s.Not(op switch
                    {
                        "TryItem" => _s.Compare("bvult", index, xs.Length),
                        "TryExactlyOne" => _s.Compare("=", xs.Length, OneIndex),
                        _ => nonempty
                    });
                    Allocates(st, "calls " + key, f, pc, absent);
                    stack.Add(absent.K == true ? NullLiteral : NewOption(xs.At(index), absent));
                    break;
                case "get_TailOrNull": case "get_Tail": case "Tail":
                    if (op != "get_TailOrNull") Guard(nonempty, "takes the tail of an empty list", emptyException);
                    if (xs.Prefix is { Present.K: true } prefix &&
                        (owner == ListModule ? methodArgs : typeArgs) is [var element] && Primitive(element) == "String")
                    {
                        // A cons shares the tail directly. Reindexing would
                        // join the head's string ID into every quantified read.
                        stack.Add(ListValue(prefix.Tail));
                        break;
                    }
                    Val TailIndex(Val i) => _s.Binary("bvadd", i, OneIndex);
                    stack.Add(ListValue(new(Last(), i => xs.At(TailIndex(i)))
                        { IsNullAt = i => ListElementNull(xs, TailIndex(i)) }) with { Null = _s.Not(nonempty) });
                    break;
                default:
                    if (op != "get_HeadOrDefault") Guard(nonempty, "takes the head of an empty list", emptyException);
                    if (st.Path.K != false)
                    {
                        Val head = xs.At(ZeroIndex);
                        stack.Add(op == "get_HeadOrDefault" ? _s.Ite(nonempty, head, ListDefault(typeArgs[0])) : head);
                    }
                    break;
            }
        }
        return true;
    }

    static bool ListRead(Callee c) => c.ReferencedAssembly == "FSharp.Core" && c.HasThis
        && Short(c.Key) is ListType + "::get_TailOrNull" or ListType + "::get_HeadOrDefault"
            or ListType + "::get_Length" or ListType + "::get_Item";

    static bool DecimalExpression(Callee c, ILOpCode op) =>
        c.ReferencedAssembly is "System.Runtime" or "netstandard" or "System.Private.CoreLib"
        && (op == ILOpCode.Newobj && c.Key.StartsWith("System.Decimal::.ctor(", StringComparison.Ordinal)
            || c.Key is "System.Decimal::op_Addition(System.Decimal,System.Decimal)System.Decimal"
                or "System.Decimal::op_UnaryNegation(System.Decimal)System.Decimal");

    // In optimized F# the list predicates are often emitted as local loops.
    // Accept only the exact empty-case and tail step, with a pure expression
    // on the head and unchanged scalar arguments. The empty arm returns
    // a Boolean for forall/exists or calls indexNotFound for List.find.
    bool ListPredicateLoop(Callee c, string? recordType, out bool exists, out RecordLoop? recordLoop)
    {
        recordLoop = null;
        exists = false;
        if (c.Def is not { M.IsFSharp: true } fn || c.HasThis) return false;
        string name = MethodName(c.Key);
        if (!name.StartsWith("loop@", StringComparison.Ordinal) &&
            !name.StartsWith("contains@", StringComparison.Ordinal)) return false;
        int last = c.Sig.ParameterTypes.Length - 1;
        if (last is < 0 or > 3 || !c.Sig.ParameterTypes[last].StartsWith(ListType + "<", StringComparison.Ordinal))
            return false;
        string item = FunctionalTypes(c.Sig.ParameterTypes[last])[0];
        if (recordType != null && item != recordType) return false;
        bool find = c.Sig.ReturnType != "Boolean";
        if (find)
        {
            if (c.Sig.ReturnType != item) return false;
            if (Primitive(item) == "String") CheckElementName(item);
            else if (ReferenceListElement(item)) recordType = item;
            else return false;
        }
        Module m = fn.M;
        var md = m.R.GetMethodDefinition(fn.H);
        if (md.RelativeVirtualAddress == 0) return false;
        var il = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader();
        bool Byte(int b) => il.RemainingBytes > 0 && il.ReadByte() == b;
        bool Op(ILOpCode op) => Byte((int)op);
        bool Call(string name)
        {
            if (!Op(ILOpCode.Call) || il.RemainingBytes < 4) return false;
            var call = world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32()));
            return FSharpMember(call) && call.HasThis && Short(call.Key) == ListType + "::" + name;
        }
        int arg = (int)ILOpCode.Ldarg_0;
        if (!Byte(arg + last) || !Call("get_TailOrNull") || !Op(ILOpCode.Brfalse_s) || !Byte(2)
            || !Op(ILOpCode.Br_s) || !Byte(find ? 8 : 2)) return false;
        if (find)
        {
            if (!Byte(0xfe) || !Byte((int)ILOpCode.Tail & 0xff) || !Op(ILOpCode.Call) || il.RemainingBytes < 4)
                return false;
            var missing = world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32()));
            if (!FSharpMember(missing) || missing.HasThis || missing.Key != ListModule + "::indexNotFound()!!0`1"
                || missing.MethodArgs is not [var result] || result != item) return false;
            exists = true;
        }
        else
        {
            if (il.RemainingBytes == 0) return false;
            var initial = (ILOpCode)il.ReadByte();
            if (initial is not (ILOpCode.Ldc_i4_0 or ILOpCode.Ldc_i4_1)) return false;
            exists = initial == ILOpCode.Ldc_i4_0;
        }
        if (!Op(ILOpCode.Ret) || !Byte(arg + last)) return false;
        // A constant predicate can eliminate the conditional entirely.
        // Accept just the direct head return or the unconditional tail step.
        if (find && last == 0 && il.RemainingBytes == 6)
        {
            if (!Call("get_HeadOrDefault") || !Op(ILOpCode.Ret)) return false;
            recordLoop = RecordLoop.ConstantFind(true);
            return true;
        }
        if (!Op(ILOpCode.Stloc_0) || !Op(ILOpCode.Ldloc_0) || !Call("get_TailOrNull")) return false;
        if (find && last == 0 && il.RemainingBytes == 4)
        {
            if (!Op(ILOpCode.Starg_s) || !Byte(0) || !Op(ILOpCode.Br_s) || il.ReadSByte() + il.Offset != 0)
                return false;
            recordLoop = RecordLoop.ConstantFind(false);
            return true;
        }
        if (!Op(ILOpCode.Stloc_1)) return false;
        // F# drops the head load when the predicate only uses a capture.
        int start = il.Offset;
        bool head = Op(ILOpCode.Ldloc_0);
        if (head)
        {
            if (!Call("get_HeadOrDefault") || !Op(ILOpCode.Stloc_2)) return false;
            start = il.Offset;
        }
        else if (recordType == null || find) return false;
        else il.Offset = start;
        // An inlined && or || may jump directly to the same two exits as
        // the last comparison. Validate every intervening call and require
        // all short-circuit edges to land at a complete exit.
        List<int>? shortcuts = null;
        bool literal = false;
        while (il.RemainingBytes > 0)
        {
            bool afterLiteral = literal;
            literal = false;
            int code = il.ReadByte();
            if (code == 0xfe && il.RemainingBytes > 0) code = 0xfe00 | il.ReadByte();
            var op = (ILOpCode)code;
            if (op is >= ILOpCode.Brfalse_s and <= ILOpCode.Blt_un_s)
            {
                if (il.RemainingBytes < 2) return false;
                int dest = il.ReadSByte() + il.Offset;
                // ReturnValue takes two bytes. Step reloads the captures
                // and tail, stores each argument and branches to the head.
                if (!find && recordType == null && il.RemainingBytes > 2 + 3 * (last + 1) + 2)
                {
                    (shortcuts ??= []).Add(dest);
                    continue;
                }
                var exit = find ? ILOpCode.Ldloc_2 : exists ? ILOpCode.Ldc_i4_1 : ILOpCode.Ldc_i4_0;
                bool ReturnValue() => Op(exit) && Op(ILOpCode.Ret);
                bool Step()
                {
                    for (int i = 0; i < last; i++)
                        if (!Byte(arg + i)) return false;
                    if (!Op(ILOpCode.Ldloc_1)) return false;
                    for (int i = last; i >= 0; i--)
                        if (!Op(ILOpCode.Starg_s) || !Byte(i)) return false;
                    return Op(ILOpCode.Br_s) && il.RemainingBytes > 0 && il.ReadSByte() + il.Offset == 0;
                }
                int end = il.Offset;
                bool jumpToStep = dest == end + 2;
                if (!(jumpToStep ? ReturnValue() && Step() : Step() && dest == il.Offset && ReturnValue())
                    || il.RemainingBytes != 0) return false;
                if (shortcuts?.Any(target => target != end && target != dest) == true) return false;
                if (recordType != null)
                    recordLoop = new(start, end, head, jumpToStep == exists, find);
                return true;
            }
            // fsc may spill the inner list just before calling its forall loop.
            if (op == ILOpCode.Stloc_3 && Op(ILOpCode.Ldloc_3)) continue;
            if (recordType == null && op is ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj or ILOpCode.Ldfld)
            {
                if (il.RemainingBytes < 4) return false;
                int token = il.ReadInt32();
                if (op == ILOpCode.Ldfld) continue;
                var call = world.Resolve(m, MetadataTokens.EntityHandle(token));
                if (DecimalExpression(call, op) || DecimalComparison(call) || ListRead(call)) continue;
                // The optimized loop receives its predicate as an argument.
                // ResolveInvocation checks the concrete callback on dispatch.
                if (op is ILOpCode.Call or ILOpCode.Callvirt && CallbackCall(call, op) != CallbackEffect.Unknown) continue;
                // A record's string length is a read-only predicate input.
                // Keep the ordinary null obligation on the selected head.
                if (op is ILOpCode.Call or ILOpCode.Callvirt && call.Key == "System.String::get_Length()Int32")
                {
                    RequireFrameworkMember(call);
                    continue;
                }
                if (op != ILOpCode.Call || call.HasThis || call.Def is not { } target || WritesMemory(target))
                    return false;
                continue;
            }
            // F# boxes a string as itself for isNull. Literal comparisons
            // and the null test still execute in the singleton predicate.
            if (Primitive(item) == "String" && op is ILOpCode.Ldstr or ILOpCode.Ldnull or ILOpCode.Box)
            {
                if (OperandSize(op) > il.RemainingBytes) return false;
                if (op == ILOpCode.Box)
                {
                    if (Primitive(m.TypeName(MetadataTokens.EntityHandle(il.ReadInt32()))) != "String") return false;
                }
                else il.Offset += OperandSize(op);
                continue;
            }
            // Recognize the loop boundary even for a boxed null check or
            // setter. RecordTest validates the body before any summary.
            // F# emits a native conversion after the literal in 1un or 1n.
            // Leave both instructions to the regular width-aware interpreter.
            literal = op is >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i8;
            if (!(code >= arg && code < arg + last || IlRules.PredicateInstruction((int)op)
                || afterLiteral && op is ILOpCode.Conv_u or ILOpCode.Conv_i
                || recordType != null && op is ILOpCode.Ldfld or ILOpCode.Stfld or ILOpCode.Call or ILOpCode.Callvirt
                || op == ILOpCode.Box && RecordState(item))) return false;
            if (OperandSize(op) > il.RemainingBytes) return false;
            il.Offset += OperandSize(op);
        }
        return false;
    }

    // A derived List<T> or HashSet<T> can reimplement IEnumerable<T>.
    // Recognize xs.GetType() == typeof(...) and its negation. The test
    // belongs to the object and only constrains paths that establish it.
    readonly Dictionary<int, Cond> _exactCollections = new();

    bool CollectionTypeTest(Module m, Val value, ref BlobReader rest, [System.Diagnostics.CodeAnalysis.NotNullWhen(true)] out Cond? result)
    {
        result = null;
        var r = rest;
        int id;
        string expected;
        if (value.Table is { Region: >= 0, HashSetKey: { } key } set)
        {
            id = set.Region;
            expected = HashSetType + "<" + key + ">";
        }
        else if (value.Ref is { Offset.K: 0 } at && _regions[at.Mem].Fields?.Type is string list && ListElem(list) != null)
        {
            id = at.Mem;
            expected = list;
        }
        else return false;
        if (r.RemainingBytes < 15 || r.ReadByte() != (byte)ILOpCode.Ldtoken ||
            m.TypeName(MetadataTokens.EntityHandle(r.ReadInt32())) != expected || r.ReadByte() != (byte)ILOpCode.Call)
            return false;
        var fromHandle = world.Resolve(m, MetadataTokens.EntityHandle(r.ReadInt32()));
        if (fromHandle.HasThis || fromHandle.Key != "System.Type::GetTypeFromHandle(System.RuntimeTypeHandle)System.Type"
            || r.ReadByte() != (byte)ILOpCode.Call) return false;
        var compare = world.Resolve(m, MetadataTokens.EntityHandle(r.ReadInt32()));
        bool equal = compare.Key == "System.Type::op_Equality(System.Type,System.Type)Boolean";
        if (compare.HasThis || !equal && compare.Key != "System.Type::op_Inequality(System.Type,System.Type)Boolean")
            return false;
        RequireFrameworkMember(fromHandle);
        RequireFrameworkMember(compare);
        RequireKnownCollectionType(value);
        if (_regions[id].Exact) result = Cond.True;
        else if (!_exactCollections.TryGetValue(id, out result))
            _exactCollections[id] = result = _s.FreshBool(value.Table != null ? $"exact_set{id}" : $"exact_list{id}");
        if (!equal) result = _s.Not(result);
        rest.Offset = r.Offset;
        return true;
    }

    bool ExactCollection(State st, int region) => _regions[region].Exact || _standardLists.ContainsKey(region) ||
        _exactCollections.TryGetValue(region, out var exact) && !Feasible(_s.And(st.Path, _s.Not(exact)));

    ListV MutableListItems(State st, Val source, string type, string member, Frame f, int pc)
    {
        Slot element = FunctionalScalar(type);
        if (source.Ref is not { Offset.K: 0 } at || _regions[at.Mem].Fields?.Type != ListPrefix + type + ">")
            throw new Unsupported("LINQ on an unknown sequence");
        if (!ExactCollection(st, at.Mem))
            throw new Unsupported("LINQ requires an exact List<T> to rule out custom enumeration");
        UseArray(st, at.Mem, f.Method, pc);
        SpanV items = ListElements(st, at.Mem, ListElementBytes(element), member, ListStorageBytes(element));
        return new(items.Length, i => ReadScalar(ElementOf(st, items, i), element));
    }

    const string IsSubsequenceOf = "Prove::IsSubsequenceOf(" + ListType + "<!!0>," + ListType + "<!!0>)Boolean`1";
    const string IsFilterOf = "Prove::IsFilterOf(" + ListType + "<!!0>," + ListType +
        "<!!0>," + FunctionType + "<!!0,Boolean>)Boolean`1";

    int _listPredicateDepth;

    // The existential scan determines whether we stopped. Its arbitrary
    // witness need not be the first match. Select an index that matches
    // and has no earlier hit, reusing the same predicate and captured memory.
    Val FirstMatchIndex(string selector, Cond found, State st, Frame f)
    {
        var index = _s.Fresh("first_" + selector, 32);
        Cond Hit(Val i) => _s.Name($"({selector} {i.Smt})");
        var first = Quantify(ZeroIndex, index, st, f, false, false, (i, _) => _s.Not(Hit(i)));
        st.Path = _s.And(st.Path, _s.Or(_s.Not(found), _s.And(Hit(index), first)));
        return index;
    }

    Val FirstScalarMatch(ListV list, string selector, Cond found, bool required, State st, Frame f, int pc)
    {
        var index = FirstMatchIndex(selector, found, st, f);
        if (required) return list.At(index);
        Allocates(st, "calls " + ListModule + "::TryFind", f, pc, _s.Not(found));
        return NewOption(list.At(index), _s.Not(found));
    }

    bool TryCollectionQuantifier(Callee c, State st, Frame f, int pc)
    {
        string key = Short(c.Key);
        string? recordType = st.Stack.Count == 0 ? null : st.Stack[^1].List?.Records?.Type;
        bool loop = ListPredicateLoop(c, recordType, out bool exists, out var recordLoop);
        bool scan = !loop && RecordScanLoop(c, recordType, out exists);
        loop |= scan;
        bool linq = LinqPredicate(c) || c.ReferencedAssembly == "System.Linq" && c.Key == Linq + "Any(" + LinqSource + ")Boolean`1";
        if (linq)
        {
            // ArrayPredicate handles the array overload and null receivers.
            Val sequence = st.Stack[^c.Sig.ParameterTypes.Length];
            if (sequence.List == null && !(sequence.Ref is { Offset.K: 0 } at
                && _regions[at.Mem].Fields?.Type.StartsWith(ListPrefix, StringComparison.Ordinal) == true)) return false;
        }
        bool exact = c.Key == IsFilterOf && !c.HasThis;
        bool filter = exact || key == ListModule + "::Filter";
        if (exact) CheckFilterEquality(Subst(c.MethodArgs[0], f.TypeArgs), "IsFilterOf");
        const string containsCall = ListModule + "::Contains(!!0," + ListType + "<!!0>)Boolean`1";
        bool findText = loop && Primitive(c.Sig.ReturnType) == "String";
        bool find = !findText && recordLoop?.Find == true;
        bool scalarSearch = findText, contains = false;
        if (c.Key is ListFindCall or ListTryFindCall or containsCall &&
            FSharpMember(c) && !c.HasThis && c.MethodArgs.Length == 1)
        {
            string item = Subst(c.MethodArgs[0], f.TypeArgs);
            if (Primitive(item) == "String")
            {
                CheckElementName(item);
                contains = c.Key == containsCall;
                findText = c.Key == ListFindCall;
                scalarSearch = !contains;
            }
            else if (c.Key != containsCall)
            {
                find = ReferenceListElement(item);
                scalarSearch = !find && c.Key == ListTryFindCall;
                if (scalarSearch) FunctionalScalar(item);
            }
        }
        if (!loop && !linq && !exact && !find && !scalarSearch && !contains && !(c.ReferencedAssembly == "FSharp.Core" &&
            (filter || key is ListModule + "::ForAll" or ListModule + "::Exists"))) return false;
        if (_indices.Count != 0 && !(_indices.Count == 1 && loop && !exists
            && st.Stack[^1].List is { Amounts: not null, Keep: null }))
            throw new Unsupported("nested collection predicates");
        var stack = st.Stack;
        int n = c.Sig.ParameterTypes.Length;
        var args = stack.GetRange(stack.Count - n, n).ToArray();
        stack.RemoveRange(stack.Count - n, n);
        Val source = linq || exact ? args[0] : args[^1];
        NumericGuard(st, _s.Not(Smt.NullOf(source)), "enumerates a null collection", f, pc);
        if (st.Path.K == false) return true;
        ListV list;
        if (source.List != null)
            list = source.List;
        else if (linq)
        {
            list = MutableListItems(st, source, Subst(c.MethodArgs[0], f.TypeArgs),
                n == 1 ? "get_Count" : MethodName(c.Key), f, pc);
        }
        else throw new Unsupported("a predicate over an unknown list");
        // Filtering can build fresh list cells. LINQ can also allocate
        // an enumerator when the source is an F# list.
        if (f.NoAlloc)
        {
            if (linq && source.List != null) Allocates(st, "calls " + key, f, pc);
            else if (filter) Allocates(st, "calls " + key, f, pc, _s.Not(_s.NonZero(list.Length)));
        }
        if (linq && n == 1)
        {
            stack.Add(_s.FromCond(_s.NonZero(Indexed(list).Length)));
            return true;
        }
        if (linq && args[1].IsNullLiteral)
        {
            NumericGuard(st, Cond.False, "calls " + key + " with a null predicate", f, pc);
            return true;
        }
        // No callback runs on an empty F# list. In particular, the default
        // value of a reference element may not be a valid predicate input.
        if (!linq && !find && list.Length.K == 0)
        {
            if (findText) NumericGuard(st, Cond.False, "List.find has no matching element", f, pc,
                "System.Collections.Generic.KeyNotFoundException");
            else if (scalarSearch) stack.Add(NullLiteral);
            else if (exact) stack.Add(_s.FromCond(FilterEqual(list, Cond.False, args[1], st, f)));
            else if (filter) stack.Add(source);
            else
            {
                bool any = loop ? exists : contains || key == ListModule + "::Exists";
                stack.Add(_s.FromCond(any ? Cond.False : Cond.True));
            }
            return true;
        }
        DelegateV? d = null;
        if (contains) exists = true;
        else if (!loop)
        {
            exists = scalarSearch || find || filter || key.EndsWith("::Exists", StringComparison.Ordinal) || key.EndsWith("::Any", StringComparison.Ordinal);
            var fn = exact ? args[2] : args[0];
            d = linq ? args[1].Del ?? throw new Unsupported("a collection predicate not made here")
                : new(fn, FunctionTarget(fn, [Subst(c.MethodArgs[0], f.TypeArgs), "Boolean"]).RequireDefinition());
            if (linq || !SimpleSelector(d.Fn, callbacks: true))
                RequireReadOnlyPredicate(d.Fn, "a collection predicate that writes memory");
        }
        if (find || list is { Records: not null, Keep: null } && !filter && !linq &&
            (scan || recordLoop != null || RecordPredicateCall(c, list.Records.Type)))
        {
            string type = find ? (loop ? c.Sig.ReturnType : c.MethodArgs[0]) : list.Records!.Type;
            var target = loop ? c : FunctionTarget(args[0], [type, "Boolean"]);
            bool readsRecord = true;
            var test = scan ? null : RecordTest(target, type, st.Mem, args, recordLoop, out readsRecord,
                callback => RecordBody(c, false, callback, args, list, st, f, pc));
            if (test == null)
            {
                if (find || loop && !scan && !RecordScanLoop(c, type, out exists))
                    throw new Unsupported("an unsupported F# record list predicate");
                readsRecord = true;
                test = RecordBody(c, loop, d, args, list, st, f, pc);
            }
            var (found, item) = ScanRecords(Indexed(list), type, exists ? test : x => _s.Not(test(x)),
                readsRecord, find, st, f, pc);
            if (!find) stack.Add(_s.FromCond(exists ? found : _s.Not(found)));
            else if (c.Key == ListTryFindCall)
            {
                Allocates(st, "calls " + key, f, pc, _s.Not(found));
                stack.Add(NewOption(item, _s.Not(found)));
            }
            else
            {
                NumericGuard(st, found, "List.find has no matching element", f, pc,
                    "System.Collections.Generic.KeyNotFoundException");
                if (st.Path.K != false) stack.Add(item);
            }
            return true;
        }
        string? selector = null;
        int identityBefore = _stringIdentityTests;
        Cond result = Quantify(ZeroIndex, list.Length, st, f, exists, !filter, (i, range) =>
        {
            selector = "each_" + i.Smt;
            Cond selected = list.Keep?.Invoke(i) ?? Cond.True;
            var active = _s.And(range, selected);
            Cond Test(Val item, Cond path)
            {
                if (contains) return _s.And(path, StringsEqual(args[0], item, st.Mem, path));
                _listPredicateDepth++;
                try
                {
                    if (!loop) return Predicate(d!, item, path, st, f, pc);
                    var inputs = (Val[])args.Clone();
                    inputs[^1] = ListValue(new(OneIndex, _ => item));
                    // The singleton models just the current head. Its empty tail
                    // says nothing about exhaustion of the original list.
                    // The compiler can leave a generic capture on contains@.
                    var types = c.MethodArgs.Select(t => Subst(t, f.TypeArgs)).ToArray();
                    var returns = Run(c.RequireDefinition(), inputs, types, path, st.Mem, checks: f.ChecksAt(pc),
                        trackCalleesOnly: f.TracksAt(pc), findHead: findText);
                    // A returned null is also a match.
                    return findText ? returns.Aggregate(Cond.False, (any, ret) => _s.Or(any, ret.Path))
                        : PredicateResult(returns);
                }
                finally { _listPredicateDepth--; }
            }
            // Literal records can carry different list lengths and case
            // objects. Dispatch the callback at the selected source index
            // instead of joining those references into a synthetic object.
            Cond holds;
            if (list.Length.K is > 1 and <= ExactItems && list.At(ZeroIndex).Row?.Members != null)
            {
                holds = Cond.False;
                for (ulong k = 0; k < list.Length.K; k++)
                {
                    Val at = Smt.Const(k, 32);
                    holds = _s.Or(holds, Test(list.At(at), _s.And(active, _s.Compare("=", i, at))));
                }
            }
            else holds = Test(list.At(i), active);
            return exists ? holds : _s.Or(_s.Not(selected), holds);
        }, filter: filter, firstMatch: scalarSearch);
        // each_q includes the old selection and the predicate, evaluated
        // with the memory at the filter call, even if the result is unused.
        // Filtering one item preserves its index if retained. This also
        // supports the TailOrNull test emitted for List.isEmpty.
        if (scalarSearch)
        {
            if (findText) NumericGuard(st, result, "List.find has no matching element", f, pc,
                "System.Collections.Generic.KeyNotFoundException");
            if (st.Path.K != false) stack.Add(FirstScalarMatch(list, selector!, result, findText, st, f, pc));
        }
        else if (!filter) stack.Add(_s.FromCond(result));
        else
        {
            var selected = list with
            {
                Keep = i => _s.Name($"({selector} {i.Smt})"),
                TestsIdentity = list.TestsIdentity || _stringIdentityTests != identityBefore
            };
            if (exact)
            {
                Cond same = FilterEqual(selected, result, args[1], st, f);
                if (same.K == null && args[1].List is { } actual &&
                    (actual.Length.K == 0 || SameFilterSource(selected, actual)))
                    _filterChecks[same.Smt] = (selected, actual, false);
                stack.Add(_s.FromCond(same));
            }
            else if (list.Length.K == 1) stack.Add(ListValue(new(_s.Ite(result, OneIndex, ZeroIndex), list.At)));
            else stack.Add(ListValue(selected));
        }
        return true;
    }
}
