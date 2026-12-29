// A null Length denotes a list, whose Count lives at offset zero.
// An array of unknown origin can alias other inputs. Only its immutable
// length is available, and its Region is -1.
sealed record StringSequence(int Region, Val? Length, OrdinalSlice? Slice = null);
sealed record OrdinalSlice(StringSequence Input, Val Start, Val Count);

sealed partial class Proof
{
    const string StringList = ListPrefix + "String>";
    const int StringIdBytes = sizeof(int);
    int StringStride => StorageLayout.SequenceStride(nativeWidth, 't', StringIdBytes);

    // Every slot after the count holds a string id, as in a field. Keeping
    // the same offsets lets ToArray snapshot the current memory function
    // in a separate region. Later stores change only one of the two.
    Val NewStrings(State st, Val? length, string memory)
    {
        int region = _regions.Count;
        if (length is not null) StartArray(st, region, length, StringStride);
        Val size = length is null ? Smt.Const(4 + StringIdBytes * MaxArrayLength, 64) : StringOffset(length);
        _regions.Add(new(length is null ? "new List<string>" : "new string[]", size, Logical: true));
        st.Mem = st.Mem.SetItem(region, memory);
        return new Val("strings", 0, null) { Strings = new(region, length) };
    }

    Val StringOffset(Val index) => _s.Binary("bvadd", Smt.Const(4, 64),
        _s.Binary("bvmul", _s.Resize(index, 64, false), Smt.Const(StringIdBytes, 64)));

    Val UnknownStringArray(string name, Cond? nil)
    {
        Val length = _s.Fresh(name + "_len", 32);
        BoundArrayLength(length, StringStride);
        return new Val("strings", 0, null, Null: nil) { Strings = new(-1, length) };
    }

    bool _quantifiedStringStore;

    // Cache literal slots by the exact memory version. An unknown index,
    // an alias write or a join cannot reuse facts from an older version.
    readonly Dictionary<string, System.Collections.Immutable.ImmutableDictionary<ulong, string>> _literalSlots = new();

    // Preserve the text of a slice or concatenation stored in a field or
    // collection. StringIdToStore already handles short constant lengths. For
    // other lengths relate the bytes only on this store's non-null path.
    Val SequenceStringId(Val value, State st, Frame f)
    {
        Val id = StringIdToStore(value, st.Path);
        if (value.Span is { } source && source.Length.K is not (<= 64)
            && _madeIds.TryGetValue(source, out var made))
        {
            _quantifiedStringStore = true;
            SpanV stored = StringOf(made.Id).Span ?? throw new Unsupported("missing stored string");
            Cond same = Quantify(Smt.Const(0, 32), source.Length, st, f, false, false,
                (i, _) => _s.Compare("=", ElementOf(st, stored, i), ElementOf(st, source, i)));
            st.Path = _s.And(st.Path, _s.Or(Smt.NullOf(value), same));
        }
        return id;
    }

    void StringElement(State st, Frame f, int pc, Val array, Val index, Val? value)
    {
        if (value == null && array.Strings?.Slice is { } slice)
        {
            ReadOrdinal(st, f, pc, slice, index);
            return;
        }
        if (array.Strings is not { Length: { } length, Region: >= 0 } seq)
            throw new Unsupported("reference element access outside a fresh string array");
        if (index.Width is not (32 or 64))
            throw new Unsupported("a non-integer array index");
        Cond ok = _s.Compare("bvult", index, _s.Resize(length, index.Width, false));
        Oblige(st, ok, value is null ? "reads a string array out of range" : "writes a string array out of range", f.Method, pc);
        st.Path = _s.And(st.Path, ok);
        Val offset = StringOffset(index);
        if (value is null)
        {
            var mem = f.OldSites?.Contains(pc) == true ? f.LambdaEntry ?? throw new Unsupported("missing entry memory") : st.Mem;
            st.Stack.Add(StringOf(LoadMem(mem, new(seq.Region, offset), StringIdBytes)));
        }
        else
        {
            CheckWrite(st, seq.Region, offset, _s.Binary("bvadd", offset, Smt.Const(StringIdBytes, 64)), f.Method, pc);
            string before = st.Mem[seq.Region];
            st.Mem = StoreMem(st.Mem, seq.Region, offset, SequenceStringId(value, st, f), StringIdBytes);
            if (index.K is ulong position && LiteralText(value) is { } text && Smt.NullOf(value).K == false)
            {
                var slots = _literalSlots.GetValueOrDefault(before) ??
                    System.Collections.Immutable.ImmutableDictionary<ulong, string>.Empty;
                _literalSlots[st.Mem[seq.Region]] = slots.SetItem(position, text);
            }
        }
    }
}
