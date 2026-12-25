sealed partial class Proof
{
    const string NullableType = "System.Nullable`1";
    const string NullableInt = NullableType + "<Int32>";
    const string NullableCtor = NullableType + "::.ctor(!0)Void";

    // One logical byte for presence followed by the underlying scalar.
    // Keep the layout opaque so raw field accesses cannot see the encoding.
    Layout NullableLayout(string type)
    {
        if (FunctionalTypes(type) is not [var element])
            throw new Unsupported("invalid Nullable type " + type);
        return new(type, 1 + NullableElement(element).Bits / 8, true, []);
    }

    Slot NullableElement(string type)
    {
        if (UsesZeroCore() || world.AmbiguousStorage.Contains(NullableType)
            || world.Types.GetValueOrDefault(NullableType) is not { } def
            || world.Types.GetValueOrDefault("System.Object")?.M != def.M)
            throw new Unsupported("unrecognized " + NullableType);
        CheckElementName(type);
        var slot = SlotOf(type);
        if (slot.Kind != 's' || type.EndsWith('*') || IsStruct(slot) && !(type == "System.Guid" && FrameworkGuid()))
            throw new Unsupported("Nullable payload of type " + type);
        return slot;
    }

    string ShowNullable(System.Numerics.BigInteger bits, string type)
    {
        if ((bits & 255).IsZero) return "null";
        Slot item = NullableElement(FunctionalTypes(type)[0]);
        bits >>= 8;
        // Match ReadScalar's decoding of unconstrained input bytes.
        if (item.Type is "System.DateTime" or "System.DateTimeOffset" && bits > DateTime.MaxValue.Ticks)
            bits = DateTime.MaxValue.Ticks;
        return Shown(bits, item);
    }

    // The presence bit can be exact even when the payload is an abstract
    // average. Keep it through a matching store and load. A different
    // memory version or address falls back to extracting the packed byte.
    readonly Dictionary<(string Version, string Address, int Bits), Cond> _storedPresence = new();
    Cond HasNullableValue(Val packed) => packed.NullablePresence ?? _s.NonZero(CaseBits(packed, 0, 8));

    Val PackNullable(Val bits, Cond present) =>
        _s.Name($"(ite {present.Smt} (concat {bits.Smt} #x01) (_ bv0 {bits.Width + 8}))", bits.Width + 8) with { NullablePresence = present };

    Val NewNullable(Callee call, string type, Val value)
    {
        RequireFrameworkMember(call);
        Slot item = NullableElement(type);
        value = StoreTo(value, item);
        Val bits = item.Number == NumberKind.Decimal ? PackDecimal(value) : _s.Resize(value, item.Bits, false);
        return _s.Name($"(concat {bits.Smt} #x01)", item.Bits + 8);
    }

    bool NullableCall(Callee call, string[] typeArgs, State st, Frame frame, int pc)
    {
        if (!call.Key.StartsWith(NullableType + "::", StringComparison.Ordinal)) return false;
        if (!call.HasThis || typeArgs is not [var type])
            throw new Unsupported("nullable member " + call.Key);
        Slot slot = SlotOf(NullableType + "<" + type + ">");
        RefV Address() => PopNumber(st).Ref ?? throw new Unsupported("unknown Nullable receiver");
        if (call.Key == NullableCtor)
        {
            Val made = NewNullable(call, type, PopNumber(st));
            Store(st, Address(), made, slot.Bits / 8, frame, pc, slot);
            return true;
        }
        RequireFrameworkMember(call);
        bool fallback = call.Key == NullableType + "::GetValueOrDefault(!0)!0";
        if (!fallback && call.Key is not (NullableType + "::get_HasValue()Boolean"
            or NullableType + "::get_Value()!0" or NullableType + "::GetValueOrDefault()!0"))
            throw new Unsupported("nullable member " + call.Key);
        Slot item = NullableElement(type);
        Val? otherwise = fallback ? StoreTo(PopNumber(st), item) : null;
        Val packed = Load(st, Address(), slot, frame, pc);
        Cond present = HasNullableValue(packed);
        if (call.Key == NullableType + "::get_HasValue()Boolean")
            st.Stack.Add(_s.FromCond(present));
        else
        {
            var raw = CaseBits(packed, 8, item.Bits);
            Val value = item.Type == "Boolean" ? _s.FromCond(_s.NonZero(raw)) : ReadScalar(raw, item);
            if (call.Key == NullableType + "::get_Value()!0")
                NumericGuard(st, present, "reads the value of an empty Nullable", frame, pc, "System.InvalidOperationException");
            else value = _s.Ite(present, value, otherwise ?? ZeroScalar(item));
            st.Stack.Add(TypedInteger(value, item));
        }
        return true;
    }
}
