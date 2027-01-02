using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

// A reference element carries the scalar fields observed at the time of
// the read. Its null flag is separate. It has no invented object identity.
sealed record RowV(Layout Layout, Val? Payload, ImmutableDictionary<string, Val>? Members = null, ListCase? Union = null)
{
    // Named list fields have no packed representation until explicitly
    // converted. A consumer that needs one must never see a dummy value.
    public Val Fields => Payload ?? throw new Unsupported("a list record without packed fields");
}

sealed partial class Proof
{
    // The stride here is logical. Never use it for sizeof, raw spans or
    // pointer arithmetic. Reference arrays have one extra presence byte.
    readonly Dictionary<string, Layout> _rows = new();
    readonly HashSet<int> _storedObjects = new();

    bool LogicalArray(string? elem) => IsFSharpList(elem) || ArrayLayout(elem) != null || SharedOf(elem) != null;

    Slot ArraySlot(string type)
    {
        CheckElementName(type);
        if (IsFSharpList(type))
        {
            string item = FunctionalTypes(type)[0];
            if (!PackedListElement(item))
                throw new Unsupported("an array of lists of " + item);
            return new Slot(0, 0, false, 'S', 8) { Type = "array", Elem = type };
        }
        if (SharedOf(type) != null)
            return new Slot(0, 0, false, 'S', AddressBytes) { Type = "array", Elem = type };
        string elem = Primitive(type);
        if (type == NullableInt)
        {
            // The existing nullable encoding uses one presence byte
            // followed by four payload bytes, without CLR padding.
            var nullable = LayoutOf(type);
            _rows[type] = nullable;
            return new Slot(0, 0, false, 'S', nullable.Size) { Type = "array", Elem = type };
        }
        if (world.Enums.TryGetValue(type, out string? underlying))
            return new Slot(0, 0, false, 'S', SizeOf(underlying)) { Type = "array", Elem = type };
        if (!world.Types.TryGetValue(type, out var definition) || definition is not var (m, h) || elem != type
            || Enum.TryParse<PrimitiveTypeCode>(elem, out _) || elem is "Decimal" or "Half")
            return new Slot(0, 0, false, 'S', SizeOf(type)) { Type = "array", Elem = elem };

        var layout = LayoutOf(type);
        if (layout.Fields.Count == 0 || layout.Fields.Any(f => !RowField(f.Slot) &&
                (layout.IsValueType || f.Slot.Kind != 'o'))
            || !layout.IsValueType && (!IsSealed(type) || InvariantOf(type) is not null
                || m.TypeName(m.R.GetTypeDefinition(h).BaseType) != "System.Object"))
            throw new Unsupported("an array of " + type + " needs a struct or sealed class with only scalar fields, structs of those or options of numbers");
        int stride = StorageLayout.RowBytes(layout.Size, layout.IsValueType);
        if (stride < 0)
            throw new Unsupported("a record array element too wide to represent");
        _rows[type] = layout;
        return new Slot(0, 0, false, 'S', stride)
            { Type = "array", Elem = type };
    }

    // Only these fields may be read. A sealed class can also carry an
    // opaque object reference. A row read must reject that field before
    // interpreting its bytes as an object ID. Struct copies have no such guard.
    bool RowField(Slot slot) => slot.Cases is { } cases
        ? cases is { First: null, Other: { Kind: 's', Cases: null } payload } && !IsStruct(payload)
        : slot.Kind == 's' && (!IsStruct(slot) || PlainStruct(slot.RequireType()));

    Layout? ArrayLayout(string? elem) => elem is null ? null : _rows.GetValueOrDefault(elem);

    bool NonNullRows(MethodRef method, int seq, string declared, string[] typeArgs)
    {
        bool list = ListLike(declared);
        if (!list && !declared.EndsWith("[]", StringComparison.Ordinal)) return false;
        string element = list ? declared[(declared.IndexOf('<') + 1)..^1] : declared[..^2];
        string rows = Subst(element, typeArgs);
        if (list && SharedOf(rows) == null) return false;
        if (ArrayLayout(rows) is not { IsValueType: false } && SharedOf(rows) == null
            || method.M.Nullness(method.H, seq, argument: 1) != 1)
            return false;
        return !element.StartsWith("!!", StringComparison.Ordinal)
            || int.TryParse(element.AsSpan(2), out int index) && method.M.NonNullTypeParameter(method.H, index);
    }

    // Project the original bytes onto valid input options. An inconsistent
    // wrapper becomes None. Every legal input is unchanged for a suitable
    // option_data, shared with scalar arguments and all other arrays.
    // Do this before stores and copies so a fresh Some keeps its actual ID.
    string InputRowMemory(string raw, Slot array)
    {
        if (SharedOf(array.Elem) is { } shared) return SharedInputMemory(shared, raw, nonNull: false);
        // Initial list descriptors cannot name a list created by a later
        // store. Keep zero for null and the presence bit for a real [].
        if (IsFSharpList(array.Elem))
            return _s.MemFn($"(ite (= (bvand a (_ bv7 64)) (_ bv7 64)) (bvand ({raw} a) (_ bv{(NewIds - 1) >> 24} 8)) ({raw} a))");
        if (ArrayLayout(array.Elem) is not { } row) return raw;
        string Bytes(int start, int count)
        {
            var parts = Enumerable.Range(start, count).Reverse()
                .Select(n => $"({raw} (bvadd base_addr (_ bv{n} 64)))");
            return count == 1 ? parts.Single() : $"(concat {string.Join(" ", parts)})";
        }

        string original = $"({raw} a)", body = original;
        foreach (var (_, offset, slot) in row.Fields)
        {
            if (slot.Cases is not { OptionElement: string type } cases) continue;
            int width = cases.Other.Bits;
            string id = Bytes(offset, 4);
            string payload = Bytes(offset + cases.OtherAt / 8, width / 8);
            string data = width == 64 ? payload : $"((_ zero_extend {64 - width}) {payload})";
            string expected = $"(concat (_ bv{OptionTypeIndex(type)} 32) {data})";
            string valid = $"(and (bvult tag (_ bv{NewIds} 32)) (= (option_data tag) {expected}))";
            if (cases.Other.Type == "Boolean")
                valid = $"(and {valid} (bvule {payload} #x01))";
            string inTag = $"(bvult (bvsub pos (_ bv{offset} 64)) (_ bv4 64))";
            body = $"(ite (and {inTag} (let ((tag {id})) (not {valid}))) #x00 {body})";
        }
        if (body == original) return raw;
        return _s.MemFn($"(let ((pos (bvurem a (_ bv{array.ElemBytes} 64)))) " +
            $"(let ((base_addr (bvsub a pos))) {body}))");
    }

    // Set only the presence byte of each input row. Keep it in memory
    // so stores, copies and joins through any alias still see real bytes.
    // Fresh arrays start in ZeroMem just as they do without annotations.
    readonly Dictionary<string, string> _presentRows = new();
    string NonNullRowMemory(string raw, Slot array)
    {
        if (SharedOf(array.Elem) is { } shared) return SharedInputMemory(shared, raw, nonNull: true);
        int stride = array.ElemBytes;
        string fn = _s.MemFn($"(ite (= (bvurem a (_ bv{stride} 64)) (_ bv{stride - 1} 64)) #x01 ({raw} a))");
        _presentRows.Add(fn, raw);
        return fn;
    }

    // A counterexample can choose any slot, even one the callee never
    // reads. The index belongs only to this obligation, never to the path.
    int _rowChecks;
    Cond RowsPresent(ImmutableDictionary<int, string> mem, Val array)
    {
        if (Smt.NullOf(array).K == true) return Cond.True;
        if (RowRegion(array) is int region)
            return _s.Or(Smt.NullOf(array), RegionRowsPresent(mem, region));

        // A conditional return can still hold several possible arrays.
        // Only the selected array owes the contract. Keep unknown ids
        // outside the set of choices that can discharge it.
        if (array.Obj?.Beyond is string why) throw new Unsupported(why);
        if (ArrayRefOf(array) is not (Val id, int[] regions, "array"))
            throw new Unsupported("checking elements of an unresolved record array");
        Cond valid = Smt.NullOf(array);
        foreach (int candidate in regions)
        {
            Cond selected = _s.Compare("=", id, IdOf(candidate));
            valid = _s.Or(valid, _s.And(selected, RegionRowsPresent(mem, candidate)));
        }
        return valid;
    }

    Cond RegionRowsPresent(ImmutableDictionary<int, string> mem, int region)
    {
        var storage = _regions[region];
        if (SharedListOf(storage.Fields?.Type) is { } listed) return SharedItemsPresent(listed, mem, region);
        var shared = SharedOf(storage.ArrayOf);
        if (ArrayLayout(storage.ArrayOf) is not { IsValueType: false } && shared == null || storage.ArrayLen is not Val length)
            throw new Unsupported("checking elements of a different array type");
        if (_presentRows.ContainsKey(MemoryVersion(mem, region))) return Cond.True;
        if (length.K == 0) return Cond.True;
        Val i = _s.Fresh($"rowIndex{_rowChecks++}", 32);
        _s.ArrayIndices.Add(i.Smt);
        _s.NoteAccess(i.Smt);
        Val offset = ScaledBytes(i, storage.ElemBytes);
        Val marker = _s.Binary("bvadd", offset, Smt.Const((ulong)storage.ElemBytes - 1, 64));
        Cond present = shared != null
            ? _s.Not(Smt.NullOf(ReadSharedElement(shared, mem, new(region, offset))))
            : _s.NonZero(LoadMem(mem, new(region, marker), 1));
        return _s.Or(_s.Not(_s.Compare("bvult", i, length)), present);
    }

    void CheckRowReturns(MethodRef method, Val[] args, string[] typeArgs, ImmutableDictionary<int, string> entry, List<Return> returns)
    {
        var md = method.M.R.GetMethodDefinition(method.H);
        var sig = md.DecodeSignature(new TypeText(method.M), null);
        void Check(Return ret, Val array, string what)
        {
            Cond ok = RowsPresent(ret.Mem, array);
            if (ok.K == true) return;
            if (_quiet > 0) { _quietDoubts++; return; }
            _obligations.Add(new(ret.Path, ok, what, Short(method.Key), method, -1, Trace: ret.Trace));
        }
        if (NonNullRows(method, 0, sig.ReturnType, typeArgs))
            foreach (var ret in returns)
                Check(ret, ret.RequireValue(), $"returns {RowsName(sig.ReturnType)} with a null element");
        // Check the caller's original array even if the parameter was
        // reassigned or another argument was used to write to it.
        for (int p = 0; p < sig.ParameterTypes.Length; p++)
            if (NonNullRows(method, p + 1, sig.ParameterTypes[p], typeArgs))
            {
                Val array = args[args.Length - sig.ParameterTypes.Length + p];
                if (RowRegion(array) is not int region) continue;
                foreach (var ret in returns)
                    if (MemoryVersion(entry, region) != MemoryVersion(ret.Mem, region))
                        Check(ret, array, $"leaves a null element in {(ListLike(sig.ParameterTypes[p]) ? "list" : "array")} argument {p + 1}");
            }
    }

    // Logical rows have no padding and may include a presence byte.
    // A class array stores only pointers. For structs, use the packed
    // size only for ordinary sequential fields of a single scalar width.
    // Unknown strides leave inputs with the count bound alone.
    int? ArrayStorageBytes(Slot array)
    {
        if (IsFSharpList(array.Elem) || SharedOf(array.Elem) != null) return nativeWidth / 8;
        if (ArrayLayout(array.Elem) is not { } layout) return array.ElemBytes;
        if (!layout.IsValueType) return StorageLayout.SequenceStride(nativeWidth, 'r', array.ElemBytes);
        if (layout.Type == NullableInt) return 8; // CLR aligns the Int32 payload after the presence flag.
        // The runtime's padding around a nested struct isn't modelled.
        if (layout.Fields.Any(f => f.Slot.Kind != 's' || IsStruct(f.Slot))) return null;
        var (m, h) = world.Types[layout.Type] ?? throw new Unsupported("ambiguous array element type");
        var td = m.R.GetTypeDefinition(h);
        int bits = layout.Fields[0].Slot.Bits;
        bool sequential = (td.Attributes & System.Reflection.TypeAttributes.LayoutMask) == System.Reflection.TypeAttributes.SequentialLayout;
        if (!NumericModel.PackedArray(sequential, td.GetLayout().Size,
                m.Has(td.GetCustomAttributes(), "System.Runtime.CompilerServices.InlineArrayAttribute"),
                bits, layout.Fields.Any(f => f.Slot.Bits != bits)))
            return null;
        // DateTimeOffset expands from 8 to 16 bytes. In a row of 8-byte
        // fields this preserves alignment without extra inter-field padding.
        return layout.Fields.Sum(f => ScalarStorageBytes(f.Slot));
    }

    Val ReadArrayItem(ImmutableDictionary<int, string> memory, RefV at, Slot? slot)
    {
        if (ArrayLayout(_regions[at.Mem].ArrayOf) is not { IsValueType: false } layout)
            return LoadScalar(memory, at, slot ?? throw new Unsupported("missing element type"));
        // Before any writes the fields alone can use the raw bytes,
        // avoiding a symbolic remainder per byte in quantifiers and folds.
        if (_presentRows.TryGetValue(MemoryVersion(memory, at.Mem), out string? raw))
            return new Val("row", 0, null) { Row = new(layout, LoadMem(memory.SetItem(at.Mem, raw), at, layout.Size)) };
        Val data = LoadMem(memory, at, layout.Size);
        var marker = new RefV(at.Mem, _s.Binary("bvadd", at.Offset, Smt.Const((ulong)layout.Size, 64)));
        return new Val("row", 0, null, Null: _s.Not(_s.NonZero(LoadMem(memory, marker, 1))))
            { Row = new(layout, data) };
    }

    void StoreRow(State st, RefV at, Layout layout, Val item, Frame f, int pc)
    {
        Val data;
        if (item.IsNullLiteral || Smt.NullOf(item).K == true)
            data = Smt.Const(0, ByteRanges.Bits(layout.Size));
        else if (item.Row is { } row && row.Layout == layout)
            data = row.Fields;
        else if (item.Ref is { } obj && obj.Offset.K == 0
            && _regions[obj.Mem] is { IsObject: true } region && region.Fields == layout)
        {
            data = LoadMem(st.Mem, obj, layout.Size);
            _storedObjects.Add(obj.Mem);
        }
        else
            throw new Unsupported(RowStore);
        int bytes = StorageLayout.RowBytes(layout.Size, false);
        Val present = _s.Ite(Smt.NullOf(item), Smt.Const(0, 8), Smt.Const(1, 8));
        // StoreMem writes the low byte first. The high byte of this
        // concatenation lands at offset layout.Size, after the fields.
        bool preserves = Smt.NullOf(item).K == false && _presentRows.ContainsKey(MemoryVersion(st.Mem, at.Mem));
        Store(st, at, _s.Name($"(concat {present} {data})", ByteRanges.Bits(bytes)), bytes, f, pc);
        // A whole non-null row replaces another. Only this new memory
        // version inherits the fact, never the region or a later null write.
        if (preserves) _presentRows[st.Mem[at.Mem]] = st.Mem[at.Mem];
    }

    // A struct receiver may itself be a slot. For reference rows a write
    // can precede the first field read, so check both orders.
    string? _structReceiver;
    readonly HashSet<string> _fieldRows = new();
    readonly HashSet<string> _writtenInputTypes = new();

    void CheckFieldRows(Cond path, Val id, Layout row)
    {
        bool holdsReceiver = _structReceiver is { } receiver && (row.IsValueType && row.Type == receiver || Holds(row, receiver));
        if (!holdsReceiver && (row.IsValueType || _fieldRows.Contains(row.Type)))
            return;
        // The pool includes speculative inputs even for a freshly stored
        // array. Check the actual id on each path, including cache hits.
        Cond input = _s.And(_s.NonZero(id), _s.Compare("bvult", id, Smt.Const(NewIds, 32)));
        if (!Feasible(_s.And(path, input)))
            return;
        if (holdsReceiver)
            throw new Unsupported("the struct receiver may be an element of an array field");
        if (_writtenInputTypes.Contains(row.Type))
            throw new Unsupported(RowObjectWrite);
        _fieldRows.Add(row.Type);
    }

    // A stored object can also be reached through another reference.
    // Reject changes through aliases instead of keeping stale copies.
    void CheckRowWrite(int region)
    {
        if (_foldObjects.Contains(region))
            throw new Unsupported("a write to an object used as a fold accumulator");
        if (_storedObjects.Contains(region))
            throw new Unsupported(RowObjectWrite);
        if (_regions[region] is { IsObject: true, PreExisting: true, Fields: { } layout })
        {
            if (_fieldRows.Contains(layout.Type) || _inputArrays.Any(k => _regions[k].ArrayOf == layout.Type))
                throw new Unsupported(RowObjectWrite);
            _writtenInputTypes.Add(layout.Type);
        }
    }

    // A getter is allowed in read-only projections only when its entire
    // body reads a field. No virtual dispatch or arbitrary user code.
    bool FieldGetter(Callee c) => FieldAccessor(c, setter: false);

    bool FieldAccessor(Callee c, bool setter)
    {
        if (!c.HasThis || c.Sig.ParameterTypes.Length != (setter ? 1 : 0) || c.Def is not { } fn
            || !MethodName(c.Key).StartsWith(setter ? "set_" : "get_", StringComparison.Ordinal) || Overridable(fn))
            return false;
        int at = fn.M.R.GetMethodDefinition(fn.H).RelativeVirtualAddress;
        if (at == 0) return false;
        var il = fn.M.Pe.GetMethodBody(at).GetILReader();
        return il.Length == (setter ? 8 : 7) && il.ReadByte() == (byte)ILOpCode.Ldarg_0
            && (!setter || il.ReadByte() == (byte)ILOpCode.Ldarg_1)
            && il.ReadByte() == (byte)(setter ? ILOpCode.Stfld : ILOpCode.Ldfld)
            && OpenName(FieldOwner(FieldName(fn.M, il.ReadInt32()))) == DeclaringType(fn) && il.ReadByte() == (byte)ILOpCode.Ret;
    }

    bool RowRead(Module m, Instruction x)
    {
        if (x.Code is ILOpCode.Callvirt or ILOpCode.Call)
            return FieldGetter(world.Resolve(m, MetadataTokens.EntityHandle(x.Operand)));
        if (x.Code == ILOpCode.Box)
            return TrySlotOf(m.TypeName(MetadataTokens.EntityHandle(x.Operand))) is { Kind: 'r' };
        return x.Code == ILOpCode.Ldelem_ref;
    }

    // fsc binds a row and sometimes a boxed reference for a null test.
    // A struct temporary may have its address taken solely for a field
    // read, provided that its entire lifetime is inside the loop body.
    bool ArrayTemporary(Frame f, List<Instruction> code, List<Instruction> body, int j)
    {
        int t = body[j].Local;
        Slot slot = f.LocalSlots[t];
        if (slot.Kind is not ('s' or 'r') || body.Take(j).Any(x => x.Local == t))
            return false;
        // A branch can skip a temporary only if it skips all of its
        // uses. The surrounding recognizer requires forward jumps.
        int lastUse = body.Last(x => x.Local == t).Pc;
        bool Bypasses(int target) => ControlFlow.SkipsEvaluation(target, body[j].Pc, lastUse);
        if (body.Take(j).Any(x => Bypasses(x.Target) || x.SwitchTargets?.Any(Bypasses) == true))
            return false;
        if (f.LocalRegion[t] < 0) return true;
        return IsStruct(slot) && !code.Any(x => x.Local == t && (x.Pc < body[0].Pc || x.Pc > body[^1].Pc));
    }

    static bool ReadsTemporary(List<Instruction> body, int j, List<int> temps) =>
        (body[j].Code is ILOpCode.Ldloca or ILOpCode.Ldloca_s) && temps.Contains(body[j].Local)
        && (j + 1 < body.Count && body[j + 1].Code == ILOpCode.Ldfld || ReadsField(body, j + 1));

    bool ReadsFieldNext(Module m, BlobReader next)
    {
        if (next.RemainingBytes < 5) return false;
        var code = (ILOpCode)next.ReadByte();
        return code is ILOpCode.Ldfld or ILOpCode.Ldflda
            || code == ILOpCode.Call && FieldGetter(world.Resolve(m, MetadataTokens.EntityHandle(next.ReadInt32())));
    }

    // The address of a struct field used at once to read a field in it.
    static bool ReadsField(List<Instruction> body, int j)
    {
        int end = j;
        while (end < body.Count && body[end].Code == ILOpCode.Ldflda) end++;
        return end > j && end < body.Count && body[end].Code == ILOpCode.Ldfld;
    }

    static Val DeadTemporary() => new("unsupported: reference temporary after an array loop", -1, null);
}
