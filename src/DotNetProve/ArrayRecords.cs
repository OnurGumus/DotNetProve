using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

// A reference element carries the scalar fields observed at the time of
// the read. Its null flag is separate. It has no invented object identity.
sealed record RowV(Layout Layout, Val Fields);

sealed partial class Proof
{
    // The stride here is logical. Never use it for sizeof, raw spans or
    // pointer arithmetic. Reference arrays have one extra presence byte.
    readonly Dictionary<string, Layout> _rows = new();
    readonly HashSet<int> _storedObjects = new();

    Slot ArraySlot(string type)
    {
        CheckElementName(type);
        string elem = Primitive(type);
        if (world.Enums.TryGetValue(type, out string? underlying))
            return new Slot(0, 0, false, 'S', SizeOf(underlying)) { Type = "array", Elem = type };
        if (!world.Types.TryGetValue(type, out var definition) || definition is not var (m, h) || elem != type
            || Enum.TryParse<PrimitiveTypeCode>(elem, out _) || elem is "Decimal" or "Half")
            return new Slot(0, 0, false, 'S', SizeOf(type)) { Type = "array", Elem = elem };

        var layout = LayoutOf(type);
        if (layout.Fields.Count == 0 || layout.Fields.Any(f => f.Slot.Kind != 's' || IsStruct(f.Slot))
            || !layout.IsValueType && (!IsSealed(type) || InvariantOf(type) is not null
                || m.TypeName(m.R.GetTypeDefinition(h).BaseType) != "System.Object"))
            throw new Unsupported("an array of " + type + " needs a flat struct or sealed class with scalar fields");
        if (!layout.IsValueType && MemoryRanges.FieldEnd(layout.Size, 8) < 0)
            throw new Unsupported("a record array element too wide to represent");
        _rows[type] = layout;
        return new Slot(0, 0, false, 'S', layout.Size + (layout.IsValueType ? 0 : 1))
            { Type = "array", Elem = type };
    }

    Layout? ArrayLayout(string? elem) => elem is null ? null : _rows.GetValueOrDefault(elem);

    // Logical rows have no padding and may include a presence byte.
    // A class array stores only pointers. For structs, use the packed
    // size only for ordinary sequential fields of a single scalar width.
    // Unknown strides leave inputs with the count bound alone.
    int? ArrayStorageBytes(Slot array)
    {
        if (ArrayLayout(array.Elem) is not { } layout) return array.ElemBytes;
        if (!layout.IsValueType) return nativeWidth / 8;
        var (m, h) = world.Types[layout.Type] ?? throw new Unsupported("ambiguous array element type");
        var td = m.R.GetTypeDefinition(h);
        int bits = layout.Fields[0].Slot.Bits;
        if ((td.Attributes & System.Reflection.TypeAttributes.LayoutMask) != System.Reflection.TypeAttributes.SequentialLayout
            || td.GetLayout().Size != 0 || m.Has(td.GetCustomAttributes(), "System.Runtime.CompilerServices.InlineArrayAttribute")
            || bits is not (8 or 16 or 32 or 64) || layout.Fields.Any(f => f.Slot.Bits != bits))
            return null;
        return layout.Size;
    }

    Val ReadArrayItem(ImmutableDictionary<int, string> memory, RefV at, Slot? slot)
    {
        if (ArrayLayout(_regions[at.Mem].ArrayOf) is not { IsValueType: false } layout)
            return LoadScalar(memory, at, slot ?? throw new Unsupported("missing element type"));
        Val data = LoadMem(memory, at, layout.Size);
        var marker = new RefV(at.Mem, _s.Binary("bvadd", at.Offset, Smt.Const((ulong)layout.Size, 64)));
        return new Val("row", 0, null, Null: _s.Not(_s.NonZero(LoadMem(memory, marker, 1))))
            { Row = new(layout, data) };
    }

    void StoreRow(State st, RefV at, Layout layout, Val item, Frame f, int pc)
    {
        Val data;
        if (item.IsNullLiteral || Smt.NullOf(item).K == true)
            data = Smt.Const(0, layout.Size * 8);
        else if (item.Row is { } row && row.Layout == layout)
            data = row.Fields;
        else if (item.Ref is { } obj && obj.Offset.K == 0
            && _regions[obj.Mem] is { IsObject: true } region && region.Fields == layout)
        {
            data = LoadMem(st.Mem, obj, layout.Size);
            _storedObjects.Add(obj.Mem);
        }
        else
            throw new Unsupported("storing a different or unresolved object in a record array");
        int bytes = layout.Size + 1;
        Val present = _s.Ite(Smt.NullOf(item), Smt.Const(0, 8), Smt.Const(1, 8));
        // StoreMem writes the low byte first. The high byte of this
        // concatenation lands at offset layout.Size, after the fields.
        Store(st, at, _s.Name($"(concat {present} {data})", bytes * 8), bytes, f, pc);
    }

    // A stored object can also be reached through another reference.
    // Reject changes through aliases instead of keeping stale copies.
    void CheckRowWrite(int region)
    {
        if (_foldObjects.Contains(region))
            throw new Unsupported("a write to an object used as a fold accumulator");
        if (_storedObjects.Contains(region) || _regions[region] is { IsObject: true, PreExisting: true, Fields: { } layout }
            && _inputArrays.Any(k => _regions[k].ArrayOf == layout.Type))
            throw new Unsupported("a write to an object that may appear in an array");
    }

    // A getter is allowed in read-only projections only when its entire
    // body reads a field. No virtual dispatch or arbitrary user code.
    bool FieldGetter(Callee c)
    {
        if (!c.HasThis || c.Sig.ParameterTypes.Length != 0 || c.Def is not { } fn
            || !MethodName(c.Key).StartsWith("get_", StringComparison.Ordinal) || Overridable(fn))
            return false;
        int at = fn.M.R.GetMethodDefinition(fn.H).RelativeVirtualAddress;
        if (at == 0) return false;
        var il = fn.M.Pe.GetMethodBody(at).GetILReader();
        return il.Length == 7 && il.ReadByte() == (byte)ILOpCode.Ldarg_0 && il.ReadByte() == (byte)ILOpCode.Ldfld
            && FieldOwner(FieldName(fn.M, il.ReadInt32())) == DeclaringType(fn) && il.ReadByte() == (byte)ILOpCode.Ret;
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
        bool Bypasses(int target) => target > body[j].Pc && target <= lastUse;
        if (body.Take(j).Any(x => Bypasses(x.Target) || x.SwitchTargets?.Any(Bypasses) == true))
            return false;
        if (f.LocalRegion[t] < 0) return true;
        return IsStruct(slot) && !code.Any(x => x.Local == t && (x.Pc < body[0].Pc || x.Pc > body[^1].Pc));
    }

    static bool ReadsTemporary(List<Instruction> body, int j, List<int> temps) =>
        (body[j].Code is ILOpCode.Ldloca or ILOpCode.Ldloca_s) && temps.Contains(body[j].Local)
        && j + 1 < body.Count && body[j + 1].Code == ILOpCode.Ldfld;

    static Val DeadTemporary() => new("unsupported: reference temporary after an array loop", -1, null);
}
