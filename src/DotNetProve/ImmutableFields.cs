using System.Collections.Immutable;
using System.Reflection.Metadata;

// An immutable list or array in a field. The field keeps its length and a
// number that stands for its items, as a field holding an F# list does.
sealed partial class Proof
{
    readonly Dictionary<string, string> _sequenceFunctions = [];

    // A list of a class needs that class's objects shared. The first read or
    // store asks for it. Until then the field is laid out either way.
    Slot SequenceField(Module m, FieldDefinitionHandle field, string type)
    {
        string item = FunctionalTypes(type)[0];
        bool reference = Primitive(item) == "String";
        try { reference |= CodeOf(item).Shared != null; }
        catch (Unsupported e) when (e.Message == RowList) { reference = true; }
        // No annotation rules out default(ImmutableArray<T>).
        return new(0, 64, false, 'l') { Type = type, Nullness = IsImmutableArray(type) ? (byte)2 : m.FieldNullness(field),
            NonNullElements = reference && m.FieldNullness(field, 1) == 1 };
    }

    bool UnsharedItems(Slot slot)
    {
        if (!IsImmutableSequence(slot.Type)) return false;
        try { CodeOf(FunctionalTypes(slot.RequireType())[0]); }
        catch (Unsupported e) when (e.Message == RowList) { return true; }
        return false;
    }

    ListV DecodeSequence(Val bits, Slot slot, bool initial)
    {
        string type = slot.RequireType();
        var code = CodeOf(FunctionalTypes(type)[0]);
        Val length = _s.Resize(CaseBits(bits, 0, 31), 32, false), key = CaseBits(bits, 32, 32);
        if (!_sequenceFunctions.TryGetValue(code.Type, out string? items))
        {
            _sequenceFunctions.Add(code.Type, items = "sequenceAt" + _sequenceFunctions.Count);
            _s.Defs.Append($"(declare-fun {items} ((_ BitVec 32) (_ BitVec 32)) (_ BitVec {code.Bits}))\n");
        }
        string body = $"({items} {key.Smt} i)";
        if (code.Shared is { } shared) body = ObjectItem(shared, body, initial, slot.NonNullElements);
        else if (slot.NonNullElements) body = $"(ite (= {body} (_ bv0 32)) (_ bv1 32) {body})";
        if (!initial)
            for (int i = 0; i < _storedLists.Count; i++)
                if (_storedLists[i].Type == type)
                    body = $"(ite (= {key.Smt} (_ bv{NewIds + (ulong)i} 32)) ({_storedLists[i].List.Raw!.Value.Fn} i) {body})";
        _s.ItemFunctions = true;
        return ItemSequence(code, length, _s.ItemFn(code.Bits, body)).List! with { Field = (key, slot.NonNullElements) };
    }

    // What an object holds after a call or a loop that may have changed it.
    // Every store is checked against a field's type. So a list that can't
    // be null still isn't, unless a constructor is at work.
    string UnknownObject(int region)
    {
        string memory = _s.FreshMem($"havoc{_havocs++}");
        if (_constructing == 0 && _initializing < 0 && !IsCtor(_self) && _regions[region] is { IsObject: true, Fields: { IsValueType: false } layout })
            foreach (var (_, offset, slot) in layout.Fields)
                if (slot.Kind == 'l' && IsImmutableSequence(slot.Type) && RequiredField(slot, _code, layout.Type))
                {
                    AssumesInitialized.Add(layout.Type);
                    Val bits = LoadMem(ImmutableDictionary<int, string>.Empty.SetItem(region, memory), new(region, Smt.Const((ulong)offset, 64)), slot.Bits / 8);
                    Cond present = _s.NonZero(bits);
                    _s.Defs.Append($"(assert {present.Smt})\n");
                }
        return memory;
    }

    // A write to other fields leaves an immutable list or array where it was.
    void KeepSequences(ImmutableDictionary<int, string> before, ImmutableDictionary<int, string> after, WriteSummary summary)
    {
        foreach (var (region, memory) in after)
            if (_regions[region].Fields is { } layout && MemoryVersion(before, region) is var old && old != memory && _listFields.TryGetValue((region, old), out var lists))
                foreach (var (offset, list) in lists)
                    if (IsImmutableSequence(list.Type) && !summary.Writes.Keys.Any(w => w.Owner == layout.Type && (ulong)w.Offset < offset + 8 && offset < (ulong)(w.Offset + w.Bytes)))
                        RememberListField(region, memory, offset, list.Type, list.List);
    }

    // Objects there from the start have the lower addresses. After a loop or
    // a call an item can be any object, also one made since.
    static string ObjectItem(SharedClass c, string raw, bool initial, bool nonNull)
    {
        string address = $"(bvand {raw} (_ bv{(initial ? NewObjects : 2 * NewObjects) - (ulong)c.Stride} 64))";
        return !nonNull ? address : initial ? $"(bvor {address} (_ bv{c.Stride} 64))"
            : $"(ite (= {address} (_ bv0 64)) (_ bv{c.Stride} 64) {address})";
    }

    // One index that could be any valid one. So no item can be null.
    Cond SequenceItemsPresent(ListV list, Cond active)
    {
        if (list.Length.K == 0 || list.Field?.NonNullElements == true) return Cond.True;
        var (fn, item) = list.Raw ?? throw new Unsupported("an unknown immutable collection in a field");
        Val index = _s.Fresh("listCheck" + _listChecks++, 32);
        int bits = CodeOf(item).Bits;
        return _s.Or(_s.Not(active), _s.Or(_s.Not(_s.Compare("bvult", index, list.Length)),
            _s.Not(_s.Name($"(= ({fn} {index.Smt}) (_ bv0 {bits}))"))));
    }

    Val HeldValue(State st, Val v) => v.Held is { } at ? HeldValue(st, at) : v;

    Val HeldValue(State st, HeldV at) => at.Either is var (first, then, other) ? _s.Ite(first, HeldValue(st, then), HeldValue(st, other))
        : at.Field is var (place, slot, name) ? ReadListField(LoadMem(st.Mem, place, 8), slot, MemoryVersion(st.Mem, place.Mem), place, name)
        : at.IsArg ? st.Args[at.Index] : st.Locals[at.Index];

    // No pointer to one of these is ever written through.
    static bool HeldArray(Frame f, bool argument, int index) => (argument ? f.ArgSlots : f.LocalSlots)[index] is { Kind: 'l' } slot && IsImmutableArray(slot.Type);

    // `a.Length` and `a[i]` take an ImmutableArray by address.
    bool ImmutableArrayAddress(Frame f, Instruction x) => x.Code switch
    {
        ILOpCode.Ldloca or ILOpCode.Ldloca_s => IsImmutableArray(f.LocalSlots[x.Operand].Type),
        ILOpCode.Ldarga or ILOpCode.Ldarga_s => IsImmutableArray(f.ArgSlots[x.Operand].Type),
        ILOpCode.Ldflda => IsImmutableArray(FieldTypeOf(f.Method.M, (int)x.Operand)),
        _ => false
    };
}
