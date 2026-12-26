using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

// Only length and indexed reads are supported. No raw array memory is
// exposed, so a store cannot leave a stale projection of the input list.
sealed record ListArray(string Item, ListV Values, int[] Regions, Val? Selected = null);

sealed partial class Proof
{
    const string CopySignature = "(" + ListType + "<!!0>)!!0[]`1";

    static bool CopyCall(Callee c) => !c.HasThis &&
        c.Key is ArrayModule + "OfList" + CopySignature or ListModule + "::ToArray" + CopySignature && FSharpMember(c);

    bool CopiesRows(Val fn, string[] types, string item)
    {
        if (fn.Clo?.Bound != null) return false;
        var call = FunctionTarget(fn, types);
        if (!call.HasThis || !DirectHelper(call) || call.Def is not { } method) return false;
        var m = method.M;
        var md = m.R.GetMethodDefinition(method.H);
        var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress);
        if (body.ExceptionRegions.Length != 0) return false;
        var code = Instructions(new Frame { Method = method, Il = body.GetILReader() }, annotated: false);
        if (code is not [{ Code: ILOpCode.Ldarg_1 }, .., { Code: ILOpCode.Call } convert, { Code: ILOpCode.Ret }]
            || !(code.Count == 3 || code.Count == 4 && code[1].Code == ILOpCode.Tail)) return false;
        var target = world.Resolve(m, MetadataTokens.EntityHandle(convert.Operand));
        return CopyCall(target) && target.MethodArgs is [var t] && t == item;
    }

    int CopyStride(string item)
    {
        CheckElementName(item);
        if (ReferenceListElement(item)) return nativeWidth / 8;
        if (PrimitiveRules.Integral(Primitive(item))) return ScalarStorageBytes(SlotOf(item));
        throw new Unsupported("copying a list of " + item);
    }

    int CopyStorage(Val length, int stride, State st, Frame f, int pc)
    {
        var fits = _s.Compare("bvule", length, Smt.Const(MaxArrayLength, 32));
        Oblige(st, fits, "makes an array longer than Array.MaxLength", f.Method, pc);
        st.Path = _s.And(st.Path, fits);
        CheckPayload(st, length, stride, f.Method, pc);
        int id = _regions.Count;
        StartArray(st, id, length, stride);
        _regions.Add(new("list copy", ScaledBytes(length, stride), Logical: true));
        return id;
    }

    void UseCopies(State st, int[] ids, Frame f, int pc, Val? selected = null)
    {
        for (int i = 0; i < ids.Length; i++)
            UseArray(st, ids[i], f.Method, pc, selected == null ? null :
                _s.Compare("=", selected, Smt.Const((ulong)i, 32)));
    }

    static Val Copied(string item, ListV list, int[] ids, Val? selected = null) =>
        new Val("list copy", 0, null) { Copy = new(item, list, ids, selected) };

    bool ListCopyCall(Callee c, string[] types, State st, Frame f, int pc)
    {
        bool copy = CopyCall(c);
        if (!copy && !ListMapCall(c)) return false;
        if (UsesZeroCore() || nativeWidth is not (32 or 64) || _indices.Count != 0) return false;
        if (copy && types is [var element])
        {
            var value = PopNumber(st);
            NumericGuard(st, _s.Not(Smt.NullOf(value)), "copies a null list", f, pc, "System.NullReferenceException");
            if (st.Path.K == false) return true;
            var list = Indexed(value.List);
            int stride = list.CopiedRows == null ? CopyStride(element) : nativeWidth / 8;
            Allocates(st, "copies a list to an array", f, pc, _s.Not(_s.NonZero(list.Length)));
            var id = CopyStorage(list.Length, stride, st, f, pc);
            int[] rows = list.CopiedRows ?? [];
            UseCopies(st, rows, f, pc);
            st.Stack.Add(Copied(element, list, [.. rows, id]));
            return true;
        }
        if (copy || types is not [var input, var output] ||
            OpenName(input) != ListType || FunctionalTypes(input) is not [var item] || output != item + "[]" ||
            !CopiesRows(st.Stack[^2], types, item)) return false;

        Val outer = PopNumber(st);
        PopNumber(st);
        NumericGuard(st, _s.Not(Smt.NullOf(outer)), "List.map on a null list", f, pc);
        if (st.Path.K == false) return true;
        var source = Indexed(outer.List);
        // Each row can fail independently, even when the caller only
        // reads the first one. Never assume a bound on a symbolic input.
        int count = source.Entries?.Count ?? (source.Length.K is ulong n && n <= MaxListEntries
            ? (int)n : ShortReduction(st, source.Length) ? ExactItems : -1);
        if (count is < 0 or > MaxListEntries)
            throw new Unsupported($"List.map Array.ofList needs a known spine of at most {MaxListEntries} rows or a proven bound of {ExactItems}");
        Allocates(st, "maps lists to arrays", f, pc, _s.Not(_s.NonZero(source.Length)));
        int width = CopyStride(item);
        var memory = new List<int>();
        for (int rowIndex = 0; rowIndex < count; rowIndex++)
        {
            var i = Smt.Const((ulong)rowIndex, 32);
            var present = _s.Compare("bvult", i, source.Length);
            if (present.K == false) break;
            var row = source.At(i);
            NumericGuard(st, _s.Not(_s.And(present, Smt.NullOf(row))), "copies a null row", f, pc, "System.NullReferenceException");
            if (st.Path.K == false) return true;
            var size = row.IsNullLiteral ? ZeroIndex : Indexed(row.List).Length;
            memory.Add(CopyStorage(_s.Ite(present, size, ZeroIndex), width, st, f, pc));
        }
        var regions = memory.ToArray();
        UseCopies(st, regions, f, pc);
        Val At(Val i) => Copied(item, Indexed(source.At(i).List), regions, i);
        st.Stack.Add(ListValue(new(source.Length, At) { CopiedRows = regions }));
        return true;
    }

    void ReadCopy(ListArray copy, Val index, ILOpCode code, string? item, State st, Frame f, int pc)
    {
        string type = Primitive(copy.Item);
        bool correct = code switch
        {
            ILOpCode.Ldelem => item != null && Primitive(item) == type,
            ILOpCode.Ldelem_ref => copy.Item.EndsWith("[]", StringComparison.Ordinal) || ReferenceListElement(copy.Item),
            ILOpCode.Ldelem_i1 => type == "SByte",
            ILOpCode.Ldelem_u1 => type is "Byte" or "Boolean",
            ILOpCode.Ldelem_i2 => type == "Int16",
            ILOpCode.Ldelem_u2 => type is "UInt16" or "Char",
            ILOpCode.Ldelem_i4 or ILOpCode.Ldelem_u4 => type is "Int32" or "UInt32",
            ILOpCode.Ldelem_i8 => type is "Int64" or "UInt64",
            ILOpCode.Ldelem_i => type is "IntPtr" or "UIntPtr",
            _ => false
        };
        if (!correct) throw new Unsupported("a list copy read as another type");
        UseCopies(st, copy.Regions, f, pc, copy.Selected);
        var valid = _s.Compare("bvult", _s.Resize(index, 64, true), _s.Resize(copy.Values.Length, 64, false));
        NumericGuard(st, valid, "reads an array out of range", f, pc, "System.IndexOutOfRangeException");
        if (st.Path.K != false) st.Stack.Add(copy.Values.At(_s.Resize(index, 32, false)));
    }
}
