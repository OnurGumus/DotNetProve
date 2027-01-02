using System.Collections.Immutable;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

// An array of a sealed class normally holds copies of its elements' fields.
// That is enough to read them, but a write needs to know which object it
// changes. A proof that needs one is run again with every object of these
// classes in one region per class. Arrays and variables then hold addresses
// in it, so two references to one object read and write the same bytes.
sealed partial class Proof
{
    internal const string RowIdentity = "comparing array elements by object identity";
    internal const string RowJoin = "an array element meets another object";
    const string RowStore = "storing a different or unresolved object in a record array";
    const string RowFieldsOnly = "only direct field reads on reference array elements";
    const string RowObjectWrite = "a write to an object that may appear in an array";
    const string RowObjectHavoc = "a reference array and a call or loop that may change its objects";

    // Keep an address and its alignment in a single byte.
    const int MaxSharedBytes = 128;
    const int AddressBytes = 8;
    // Objects there before the method ran lie below the ones it makes.
    const ulong NewObjects = 1UL << 62;

    sealed record SharedClass(string Type, Layout Layout, int Stride)
    {
        public int Region { get; set; } = -1;
        public int Made { get; set; }
    }

    readonly Dictionary<string, SharedClass> _shared = [];
    readonly List<(string Name, SharedClass Class, Val Address, bool Element)> _sharedShown = [];

    SharedClass? SharedOf(string? type) => type is null ? null : _shared.GetValueOrDefault(type);

    internal const string RowList = "a list of objects that this method can change";

    SharedClass? SharedListOf(string? type) =>
        _shared.Count != 0 && type?.StartsWith(ListPrefix, StringComparison.Ordinal) == true && type.EndsWith('>')
            ? SharedOf(type[ListPrefix.Length..^1]) : null;

    // A list keeps references. Run the proof again with these objects
    // shared as soon as one is needed.
    void NeedSharedList(string element)
    {
        if (_shared.Count != 0 && SharedOf(element) != null || RecordBuilderElement(element) || UsesZeroCore() ||
            !world.Types.TryGetValue(element, out var definition) || definition is not var (m, h) ||
            IsValueType(m, m.R.GetTypeDefinition(h))) return;
        // Registers the class when arrays of it are supported.
        try { ArraySlot(element); }
        catch (Unsupported) { return; }
        if (ArrayLayout(element) != null) throw new Unsupported(RowList);
    }

    // Without an override, Contains and IndexOf compare references.
    bool ReferenceEquality(string type) =>
        world.Types.GetValueOrDefault(type) is var (m, h) && !Implements(type, "System.IEquatable`1<" + type + ">") &&
        m.TypeName(m.R.GetTypeDefinition(h).BaseType) is "System.Object" or "System.Enum" &&
        !m.R.GetTypeDefinition(h).GetMethods().Any(x => m.R.GetString(m.R.GetMethodDefinition(x).Name) == "Equals");

    public Proof? RetryWithSharedObjects(Unsupported e)
    {
        if (_shared.Count != 0 || _machine != null || e.Message is not
            (RowFieldsOnly or RowObjectWrite or RowObjectHavoc or RowIdentity or RowJoin or RowStore or RowList)) return null;
        if (_rules != null || _deterministic || _equivalentTo != null || _compareMutation || _mutation != null ||
            _self.M.RequiresPurity(_self.H) || _concurrent != null) return null;
        var retry = Restart(PruneCalls, _testedWriters);
        foreach (var (type, layout) in _rows)
        {
            if (layout.IsValueType) continue;
            // Input bytes of an option or a reference need their own rules.
            if (layout.Size is 0 or > MaxSharedBytes || layout.Fields.Any(f => f.Slot.Kind != 's' || f.Slot.Cases != null || !RowField(f.Slot)))
                return null;
            if (IsCtor(_self) && DeclaringType(_self) == type) return null;
            retry._shared[type] = new(type, layout, (int)System.Numerics.BitOperations.RoundUpToPowerOf2((uint)Math.Max(layout.Size, 2)));
        }
        return retry._shared.Count == 0 ? null : retry;
    }

    public Proof SharedObjectCase(int aliasCase)
    {
        var next = Restart(PruneCalls, _testedWriters);
        next.AliasCase = aliasCase;
        return next;
    }

    int SharedRegion(SharedClass c)
    {
        if (c.Region >= 0) return c.Region;
        // Not an object itself. Code that expects one object per region
        // refuses it instead of mistaking it for the object at offset 0.
        _regions.Add(new($"the {TypeShort(c.Type)} objects", Smt.Const(2 * NewObjects, 64), Logical: true, PreExisting: true));
        c.Region = _regions.Count - 1;
        _poolMem[c.Region] = _s.FreshMem($"shared{c.Region}_mem");
        return c.Region;
    }

    bool InSharedRegion(int region) => _shared.Count != 0 && _shared.Values.Any(c => c.Region == region);

    Val SharedReference(SharedClass c, Val address, bool nonNull = false) =>
        new("object", 0, null, Ref: new(SharedRegion(c), address),
            Null: nonNull ? Cond.False : _s.Compare("=", address, Smt.Const(0, 64)));

    // Every version of the array can be read, including one a call or loop
    // may have changed. Any address it can hold is aligned and below the
    // region's size, so keep just those bits of arbitrary memory.
    Val ReadSharedElement(SharedClass c, ImmutableDictionary<int, string> memory, RefV at)
    {
        return SharedElement(c, LoadMem(memory, at, AddressBytes));
    }

    Val SharedElement(SharedClass c, Val raw)
    {
        int low = System.Numerics.BitOperations.Log2((uint)c.Stride);
        Val address = _s.Name($"(concat #b0 (concat ((_ extract 62 {low}) {raw.Smt}) (_ bv0 {low})))", 64);
        return SharedReference(c, address);
    }

    static Val SharedAddress(SharedClass c, Val item) => item.IsNullLiteral || Smt.NullOf(item).K == true ? Smt.Const(0, 64)
        : item.Ref is { } target && target.Mem == c.Region ? target.Offset
        : throw new Unsupported("storing a different or unresolved object in an array or list of " + TypeShort(c.Type));

    void StoreSharedElement(SharedClass c, State st, RefV at, Val item, Frame f, int pc)
    {
        Val address = SharedAddress(c, item);
        bool preserves = Smt.NullOf(item).K == false && _presentRows.ContainsKey(MemoryVersion(st.Mem, at.Mem));
        Store(st, at, address, AddressBytes, f, pc);
        if (preserves) _presentRows[st.Mem[at.Mem]] = st.Mem[at.Mem];
    }

    // An input array holds only objects there on entry. Clearing the top
    // bits leaves them more addresses than any array has elements, also
    // when a declared non-null element gives up every second one.
    string SharedInputMemory(SharedClass c, string raw, bool nonNull)
    {
        string body = $"(ite (= (bvand a (_ bv7 64)) (_ bv7 64)) (bvand ({raw} a) #x3f) ({raw} a))";
        if (nonNull)
            body = $"(ite (= (bvand a (_ bv7 64)) (_ bv0 64)) (bvor ({raw} a) (_ bv{c.Stride} 8)) {body})";
        string fn = _s.MemFn(body);
        if (nonNull) _presentRows.Add(fn, raw);
        return fn;
    }

    // The same for a list. Its first bytes hold the count, and the others
    // have to be real addresses for a search to compare them.
    string SharedListMemory(SharedClass c, string raw, bool nonNull)
    {
        string low = $"(bvand ({raw} a) (_ bv{256 - c.Stride} 8))";
        if (nonNull) low = $"(bvor {low} (_ bv{c.Stride} 8))";
        string fn = _s.MemFn($"(ite (bvult a (_ bv{AddressBytes} 64)) ({raw} a) (ite (= (bvand a (_ bv7 64)) (_ bv7 64)) " +
            $"(bvand ({raw} a) #x3f) (ite (= (bvand a (_ bv7 64)) (_ bv0 64)) {low} ({raw} a))))");
        if (nonNull) _presentLists.Add(fn);
        return fn;
    }

    // Versions of a list's memory without a null among its elements.
    readonly HashSet<string> _presentLists = [];

    int? RowRegion(Val v) => WholeArray(v) is int array ? array
        : v.Ref is { Offset.K: 0 } at && SharedListOf(_regions[at.Mem].Fields?.Type) != null ? at.Mem : null;

    static string RowsName(string type) => ListLike(type) ? "a list" : "an array";

    Cond SharedItemsPresent(SharedClass c, ImmutableDictionary<int, string> mem, int region)
    {
        string version = MemoryVersion(mem, region);
        if (_presentLists.Contains(version) || version == ZeroMem()) return Cond.True;
        Val i = _s.Fresh($"rowIndex{_rowChecks++}", 32), count = LoadMem(mem, new(region, Smt.Const(0, 64)), 4);
        _s.ArrayIndices.Add(i.Smt);
        _s.NoteAccess(i.Smt);
        var item = ReadSharedElement(c, mem, new(region, _s.Binary("bvadd", Smt.Const(AddressBytes, 64), ScaledBytes(i, AddressBytes))));
        return _s.Or(_s.Not(_s.Compare("bvult", i, count)), _s.Not(Smt.NullOf(item)));
    }

    // Use what a predicate says about every element at this index, as
    // Element does for an array.
    void SharedListRead(Val index)
    {
        if (_indices.Count == 1) _predicateIndices.Add(index.Smt);
        if (_indices.Count != 0) return;
        _s.NoteAccess(index.Smt);
        _s.ArrayIndices.Add(index.Smt);
    }

    Val SharedInput(SharedClass c, string name, bool mayBeNull)
    {
        Val address = _s.Fresh(name, 64);
        _s.Defs.Append($"(assert (and (bvult {address.Smt} (_ bv{NewObjects} 64)) (= (bvand {address.Smt} (_ bv{c.Stride - 1} 64)) (_ bv0 64))))\n");
        if (!mayBeNull) _s.Defs.Append($"(assert (not (= {address.Smt} (_ bv0 64))))\n");
        Val value = SharedReference(c, address, !mayBeNull);
        _sharedShown.Add((name, c, address, false));
        return value;
    }

    Val NewSharedObject(SharedClass c, State st)
    {
        Val address = Smt.Const(NewObjects + (ulong)(c.Made++ * c.Stride), 64);
        int region = SharedRegion(c);
        st.Mem = StoreMem(st.Mem, region, address, Smt.Const(0, ByteRanges.Bits(c.Layout.Size)), c.Layout.Size);
        return SharedReference(c, address, nonNull: true);
    }

    // An object of the class kept anywhere else would have separate bytes.
    // Check at the end so that no way of making one can be missed.
    void CheckSharedObjects()
    {
        foreach (var c in _shared.Values)
            foreach (var region in _regions)
                if (region is { IsObject: true, Fields: { } layout } && (layout.Type == c.Type ||
                    !region.Exact && IsA(c.Type, layout.Type) != false))
                    throw new Unsupported($"{region.Name} may be one of the {TypeShort(c.Type)} objects in an array");
    }

    // ---- what a loop or a call can change

    readonly record struct SharedWrite(string Type, int Offset, int Bytes);
    readonly Dictionary<MethodRef, HashSet<SharedWrite>?> _sharedWrites = [];

    // The fields these instructions can store to, when they write nothing
    // but fields of the shared classes. Null when anything else may change.
    HashSet<SharedWrite>? SharedWrites(Module m, IEnumerable<Instruction> code, int depth)
    {
        var writes = new HashSet<SharedWrite>();
        foreach (var i in code)
            switch (i.Code)
            {
                case ILOpCode.Stfld:
                {
                    string field = FieldName(m, i.Operand), owner = FieldOwner(field);
                    if (ClosureModelled(owner)) continue;
                    // A field of another class. Only a summary of the whole
                    // method says which objects those stores can reach.
                    if (SharedOf(owner) is not { } c)
                    {
                        if (OtherField(field, owner) is not { } other) return null;
                        writes.Add(other);
                        continue;
                    }
                    string name = field[(field.LastIndexOf("::", StringComparison.Ordinal) + 2)..];
                    var at = c.Layout.Fields.Where(x => x.Name == name).ToList();
                    if (at.Count != 1) return null;
                    writes.Add(new(c.Type, at[0].Offset, at[0].Slot.Bits / 8));
                    continue;
                }
                case ILOpCode.Newobj:
                {
                    var made = world.Resolve(m, MetadataTokens.EntityHandle(i.Operand));
                    if (IsDelegateCtor(made.Key) || made.Def is { } closure && ClosureModelled(DeclaringType(closure))) continue;
                    return null;
                }
                case ILOpCode.Call or ILOpCode.Callvirt:
                {
                    var callee = world.Resolve(m, MetadataTokens.EntityHandle(i.Operand));
                    if (callee.Key.StartsWith("System.Diagnostics.Contracts.Contract::", StringComparison.Ordinal) ||
                        callee.Key.StartsWith("Prove::", StringComparison.Ordinal)) continue;
                    if (ImmutableEffectFree(callee)) continue;
                    // Execution refuses a receiver that isn't a known list.
                    if (IterationCall(callee.Key) || ListViewGetter(callee) || ConcreteListRead(callee))
                    {
                        RequireFrameworkMember(callee);
                        continue;
                    }
                    if (callee.Def is not { } fn || Overridable(fn) || callee.Sig.ReturnType.EndsWith('&') ||
                        callee.Sig.ParameterTypes.Any(t => t.EndsWith('&') || t.EndsWith('*')) ||
                        MethodWrites(fn, depth + 1) is not { } more) return null;
                    writes.UnionWith(more);
                    continue;
                }
                case ILOpCode.Ldflda or ILOpCode.Ldsflda or ILOpCode.Stsfld or ILOpCode.Ldsfld or ILOpCode.Ldelema or
                    ILOpCode.Ldarga or ILOpCode.Ldarga_s or ILOpCode.Localloc or
                    ILOpCode.Newarr or ILOpCode.Stelem or ILOpCode.Stobj or ILOpCode.Initobj or ILOpCode.Cpobj or
                    ILOpCode.Cpblk or ILOpCode.Initblk or ILOpCode.Calli or ILOpCode.Jmp:
                case >= ILOpCode.Stelem_i and <= ILOpCode.Stelem_ref:
                case >= ILOpCode.Stind_ref and <= ILOpCode.Stind_r8:
                case ILOpCode.Stind_i:
                    return null;
            }
        return writes;
    }

    SharedWrite? OtherField(string field, string owner)
    {
        try
        {
            var layout = LayoutOf(owner);
            var at = layout.Fields.Where(x => field.EndsWith("::" + x.Name, StringComparison.Ordinal)).ToList();
            return layout.IsValueType || at.Count != 1 ? null : new(owner, at[0].Offset, at[0].Slot.Bits / 8);
        }
        catch (Unsupported) { return null; }
    }

    HashSet<SharedWrite>? MethodWrites(MethodRef method, int depth)
    {
        if (_sharedWrites.TryGetValue(method, out var known)) return known;
        // A recursive call and a chain that is too long stay unknown.
        if (depth > 8) return null;
        _sharedWrites[method] = null;
        var md = method.M.R.GetMethodDefinition(method.H);
        if (md.RelativeVirtualAddress == 0 || TrustedContract(method) || OpaqueHelper(method) || _opaqueTargets.Contains(method)) return null;
        // The first use of a type can run its static constructor.
        if (method.M.R.GetTypeDefinition(md.GetDeclaringType()).GetMethods()
            .Any(h => method.M.R.GetString(method.M.R.GetMethodDefinition(h).Name) == ".cctor")) return null;
        var code = Instructions(new Frame { Method = method, Il = method.M.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader() },
            annotated: false, scanOnly: true);
        return _sharedWrites[method] = code == null ? null : SharedWrites(method.M, code, depth);
    }

    // Forget these fields of every object of their class, and nothing else.
    ImmutableDictionary<int, string> ForgetSharedFields(ImmutableDictionary<int, string> mem, HashSet<SharedWrite> writes)
    {
        foreach (var group in writes.GroupBy(w => w.Type))
        {
            var c = _shared[group.Key];
            int region = SharedRegion(c);
            string fresh = _s.FreshMem($"havoc{_havocs++}");
            string pos = $"(bvand a (_ bv{c.Stride - 1} 64))";
            string written = string.Join(" ", group.Select(w =>
                $"(and (bvule (_ bv{w.Offset} 64) {pos}) (bvult {pos} (_ bv{w.Offset + w.Bytes} 64)))"));
            mem = mem.SetItem(region, _s.MemFn($"(ite (or {written}) ({fresh} a) ({MemoryVersion(mem, region)} a))"));
        }
        return mem;
    }

    ImmutableDictionary<int, string>? SharedLoopFrame(Frame f, Loop loop, State entry)
    {
        if (_shared.Count == 0 || loop.Children.Count != 0 || LoopAddresses(f)) return null;
        return SharedWrites(f.Method.M, loop.Body, 0) is { } writes && writes.All(w => SharedOf(w.Type) != null) ? ForgetSharedFields(entry.Mem, writes) : null;
    }

    // A call that stores to a field of its own arguments leaves the same
    // field of every other object alone.
    ImmutableDictionary<int, string>? SharedCallFrame(ImmutableDictionary<int, string> mem, Val[] args, MethodRef callee)
    {
        if (_shared.Count == 0 || MethodWrites(callee, 0) is not { } writes) return null;
        if (writes.Count == 0) return mem;
        WriteSummary? summary;
        try { summary = FieldWrites(callee, 0); }
        catch (Unsupported) { summary = null; }
        if (summary == null || summary.Writes.Keys.Any(w => w.Target is not { Path: null, Created: null, Position: null } target ||
            target.Argument < 0 || target.Argument >= args.Length || !WritesDirectly(args[target.Argument], w.Owner)))
            return writes.All(w => SharedOf(w.Type) != null) ? ForgetSharedFields(mem, writes) : null;
        var frame = new WriteFrame(mem);
        var changed = mem;
        foreach (var write in summary.Writes.Keys)
        {
            var at = args[write.Target.Argument].Ref!;
            Val start = _s.Binary("bvadd", at.Offset, Smt.Const((ulong)write.Offset, 64));
            frame.Segments.Add(frame.Segments.Count, new(at.Mem, start, _s.Binary("bvadd", start, Smt.Const((ulong)write.Bytes, 64))));
            if (MemoryVersion(changed, at.Mem) == MemoryVersion(mem, at.Mem))
                changed = changed.SetItem(at.Mem, UnknownObject(at.Mem));
        }
        var kept = RestrictWrites(frame, mem, changed);
        KeepSequences(mem, kept, summary);
        return kept;
    }

    // One of the shared objects, or an object with a region of its own.
    bool WritesDirectly(Val? target, string owner) => target?.Ref is { } at && (SharedOf(owner) is { } c ? at.Mem == c.Region
        : at.Offset.K == 0 && target.Obj == null && !_constantMem.ContainsKey(at.Mem) && _regions[at.Mem] is { IsObject: true, Fields: { } layout } && layout.Type == owner);

    // ---- counterexamples

    void ShowSharedElements(SharedClass c, string name, int region, string input, int first = 0)
    {
        var memory = ImmutableDictionary<int, string>.Empty.SetItem(region, input);
        for (int i = 0; i < 16 / AddressBytes; i++)
        {
            var at = new RefV(region, Smt.Const((ulong)(first + i * AddressBytes), 64));
            _sharedShown.Add((name, c, ReadSharedElement(c, memory, at).Ref!.Offset, true));
        }
    }

    string SharedByte(SharedClass c, Val address, int k) =>
        $"({_poolMem[c.Region]} (bvadd {address.Smt} (_ bv{k} 64)))";

    IEnumerable<string> SharedModelTerms() => _sharedShown.SelectMany(s =>
        Enumerable.Range(0, s.Class.Layout.Size).Select(k => SharedByte(s.Class, s.Address, k)).Prepend(s.Address.Smt)).Distinct();

    // Name each object once, so that two references to it look the same.
    string SharedText(SharedClass c, Val address, Func<string, string?> value, Dictionary<(string, System.Numerics.BigInteger), int> names)
    {
        if (value(address.Smt) is not string bits || Literal(bits) is not System.Numerics.BigInteger at) return "?";
        if (at.IsZero) return "null";
        bool first = names.TryAdd((c.Type, at), names.Keys.Count(k => k.Item1 == c.Type) + 1);
        string label = $"{TypeShort(c.Type)}#{names[(c.Type, at)]}";
        if (!first) return label;
        // A check that only compares references never asks for the fields.
        _layouts.TryAdd(c.Type, c.Layout);
        System.Numerics.BigInteger bytes = 0;
        for (int k = c.Layout.Size - 1; k >= 0; k--)
            bytes = (bytes << 8) | (value(SharedByte(c, address, k)) is string b && Literal(b) is System.Numerics.BigInteger v ? v : 0);
        return $"{label} {Shown(bytes, new Slot(0, ByteRanges.Bits(c.Layout.Size), false) { Type = c.Type })}";
    }
}
