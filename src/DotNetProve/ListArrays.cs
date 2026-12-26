using System.Collections.Immutable;
using System.Reflection.Metadata;

sealed partial class Proof
{
    // A new IList<T>[] holds references, not copies of the lists. Recognize
    // only the framework interface with a primitive numeric element type.
    bool ListArrayElement(Module m, EntityHandle token)
    {
        if (UsesZeroCore() || token.Kind != HandleKind.TypeSpecification) return false;
        var blob = m.R.GetBlobReader(m.R.GetTypeSpecification((TypeSpecificationHandle)token).Signature);
        return blob.ReadSignatureTypeCode() == SignatureTypeCode.GenericTypeInstance &&
            blob.ReadByte() == (byte)SignatureTypeKind.Class &&
            FrameworkType(m, blob.ReadTypeHandle(), ListInterface) && blob.ReadCompressedInteger() == 1 &&
            blob.ReadSignatureTypeCode() is >= SignatureTypeCode.Boolean and <= SignatureTypeCode.Double &&
            blob.RemainingBytes == 0;
    }

    const int RowIdBytes = 4;

    Val NewListArray(State st, string elemType, Val len, MethodRef method, int pc)
    {
        // Logical object ids use four bytes. Charge native references
        // for the physical allocation on each target.
        int region = _regions.Count;
        CheckPayload(st, len, nativeWidth / 8, method, pc);
        StartArray(st, region, len, nativeWidth / 8);
        _regions.Add(new($"array of lists at {Where(method, pc)}", ScaledBytes(len, RowIdBytes),
            Logical: true, ArrayOf: elemType, ArrayLen: len, ElemBytes: RowIdBytes));
        string initial = ZeroMem();
        st.Mem = st.Mem.SetItem(region, initial);
        _listRows[(region, initial)] = ImmutableDictionary<ulong, Val>.Empty;
        return new("array", 0, null, Span: new(region, Smt.Const(0, 64), len, RowIdBytes));
    }

    // Keep the actual receiver for dispatch, keyed by the outer array's
    // memory version. A join or havoc with no known slots must stay open.
    readonly Dictionary<(int Region, string Version), ImmutableDictionary<ulong, Val>> _listRows = new();

    bool IsListArray(int region) =>
        _regions[region].ArrayOf?.StartsWith(ListInterface + "<", StringComparison.Ordinal) == true;

    Val ListRow(State st, RefV at, Frame f, int pc, Val? value = null)
    {
        if (at.Offset.K is not ulong offset)
            throw new Unsupported("a symbolic index into an array of lists");
        int region = at.Mem;
        if (!_listRows.TryGetValue((region, MemoryVersion(st.Mem, region)), out var rows))
            throw new Unsupported("an array of lists with unknown contents");
        if (value == null) return rows.GetValueOrDefault(offset, NullLiteral);

        string element = _regions[region].ArrayOf![(ListInterface.Length + 1)..^1];
        if (!value.IsNullLiteral &&
            !(WholeArray(value) is int array && _regions[array].ArrayOf == ArrayElem(element)) &&
            !(value.Ref is { Offset.K: 0 } owner && _regions[owner.Mem].Fields?.Type == ListPrefix + element + ">" &&
                ExactCollection(st, owner.Mem)))
            throw new Unsupported("an unknown list stored in an array");
        var id = ObjectId(value) ?? throw new Unsupported("a list without object identity");
        Store(st, at, id, RowIdBytes, f, pc);
        _listRows[(region, MemoryVersion(st.Mem, region))] = rows.SetItem(offset, value);
        return value;
    }
}
