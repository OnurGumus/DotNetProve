sealed partial class Proof
{
    const string StructTuplePrefix = "System.ValueTuple`";

    static bool StructTuple(string type) =>
        type.StartsWith(StructTuplePrefix, StringComparison.Ordinal) && type.EndsWith('>');

    // F# struct (a, b) and a C# tuple: two to seven plain values under the
    // framework's field names. Like any struct here, without padding.
    Layout TupleLayout(string type)
    {
        string open = OpenName(type);
        if (world.AmbiguousStorage.Contains(open)
            || world.Types.GetValueOrDefault(open) is not { } def
            || world.Types.GetValueOrDefault("System.Object")?.M != def.M)
            throw new Unsupported("unrecognized " + open);
        string[] items = FunctionalTypes(type);
        if (items.Length is < 2 or > 7 || open != StructTuplePrefix + items.Length)
            throw new Unsupported("a struct tuple of " + items.Length + " values");
        // Zero lays consecutive Int32 fields out without padding at both
        // native widths. Other element layouts need a separate check.
        if (UsesZeroCore() && (nativeWidth == 16 || items.Any(item => item != "Int32")))
            throw new Unsupported("a Zero tuple with an unverified layout");
        var fields = new List<(string, int, Slot)>();
        int size = 0;
        foreach (string item in items)
        {
            CheckElementName(item);
            Slot slot = SlotOf(item);
            // The layout is keyed by the closed name, which the walks over
            // object fields don't look up. Admit no reference at any depth.
            if (slot.Kind != 's' || item.EndsWith('*') || IsStruct(slot) && !PlainStruct(slot.RequireType()))
                throw new Unsupported($"a struct tuple holding {item}");
            fields.Add(($"Item{fields.Count + 1}", size, slot));
            size = MemoryRanges.FieldEnd(size, slot.Bits);
            if (size < 0) throw new Unsupported("a struct tuple too wide to represent");
        }
        return new(type, size, true, fields);
    }

    bool PlainStruct(string type) => LayoutOf(type).Fields is { Count: > 0 } fields &&
        fields.All(f => f.Slot.Kind == 's' && f.Slot.Cases == null && (!IsStruct(f.Slot) || PlainStruct(f.Slot.RequireType())));

    // Every number in it has one width, so the runtime adds no padding and
    // the size here is the real one.
    bool PackedStruct(string type) => PlainStruct(type) && PackedBits(type) != 0;

    int PackedBits(string type)
    {
        if (world.Types.GetValueOrDefault(type) is not var (m, h)) return 0;
        var td = m.R.GetTypeDefinition(h);
        int[] bits = LayoutOf(type).Fields.Select(f => IsStruct(f.Slot) ? PackedBits(f.Slot.RequireType())
            : FrameworkTime(f.Slot.Type) ? 0 : f.Slot.Bits).Distinct().ToArray();
        bool sequential = (td.Attributes & System.Reflection.TypeAttributes.LayoutMask) == System.Reflection.TypeAttributes.SequentialLayout;
        return NumericModel.PackedArray(sequential, td.GetLayout().Size,
            m.Has(td.GetCustomAttributes(), "System.Runtime.CompilerServices.InlineArrayAttribute"), bits[0], bits.Length != 1) ? bits[0] : 0;
    }

    // The framework constructor only copies its arguments into the fields.
    bool NewStructTuple(Callee ctor, string[] typeArgs, Func<Val> pop, State st, Frame frame, int pc, out Val made)
    {
        made = null!;
        if (!ctor.Key.StartsWith(StructTuplePrefix, StringComparison.Ordinal) || typeArgs.Length is < 2 or > 7
            || !ctor.Sig.ParameterTypes.SequenceEqual(Enumerable.Range(0, typeArgs.Length).Select(i => "!" + i)))
            return false;
        RequireFrameworkMember(ctor);
        string type = $"{StructTuplePrefix}{typeArgs.Length}<{string.Join(",", typeArgs)}>";
        Layout layout = LayoutOf(type);
        var values = new Val[typeArgs.Length];
        for (int i = values.Length - 1; i >= 0; i--) values[i] = StoreTo(pop(), layout.Fields[i].Slot);
        _regions.Add(new($"new {type} at {Where(frame.Method, pc)}", Smt.Const((ulong)layout.Size, 64), Logical: true, Fields: layout, Exact: true));
        int region = _regions.Count - 1;
        st.Mem = st.Mem.SetItem(region, ZeroMem());
        for (int i = 0; i < values.Length; i++)
        {
            var (_, offset, slot) = layout.Fields[i];
            Store(st, new(region, Smt.Const((ulong)offset, 64)), values[i], slot.Bits / 8, frame, pc, slot);
        }
        made = LoadMem(st.Mem, new(region, Smt.Const(0, 64)), layout.Size);
        return true;
    }
}
