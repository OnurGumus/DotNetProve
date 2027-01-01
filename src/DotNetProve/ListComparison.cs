using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    const string ListCompareWith = ListModule + "::CompareWith(" + FunctionType + "<!!0," +
        FunctionType + "<!!0,Int32>>," + ListType + "<!!0>," + ListType + "<!!0>)Int32`1";

    enum ListOrder { Equal, Ordinal, ReverseOrdinal, Signed }

    // Only these bodies can omit all calls after the first mismatch.
    // In particular, a comparer returning zero may still write or throw.
    ListOrder? ListComparer(MethodRef fn, string item, List<Instruction> expression, bool loop)
    {
        if (expression is [{ Code: ILOpCode.Ldc_i4_0 }]) return ListOrder.Equal;
        bool Left(Instruction x) => loop ? x.LoadsLocal && x.Local == 5 : x.Code == ILOpCode.Ldarg_1;
        bool Right(Instruction x) => loop ? x.LoadsLocal && x.Local == 4 : x.Code == ILOpCode.Ldarg_2;
        if (item == "String" && expression is [var a, var b, { Code: ILOpCode.Call } call])
        {
            var target = world.Resolve(fn.M, MetadataTokens.EntityHandle(call.Operand));
            if (target.HasThis || target.Key != "System.String::CompareOrdinal(String,String)Int32") return null;
            RequireFrameworkMember(target);
            if (Left(a) && Right(b)) return ListOrder.Ordinal;
            if (Right(a) && Left(b)) return ListOrder.ReverseOrdinal;
        }
        if (item == "Int32" && expression is [var x, var y, { Code: ILOpCode.Cgt }, var u, var v,
            { Code: ILOpCode.Clt }, { Code: ILOpCode.Sub }] && Left(x) && Right(y) && Left(u) && Right(v))
            return ListOrder.Signed;
        return null;
    }

    // fsc inlines compareWith into a loop with two cursors. Check every
    // edge, including the sign of the three exhaustion results and the
    // return of the original comparison value (not just its sign).
    ListOrder? ListComparisonLoop(MethodRef fn, string item, List<Instruction> code, int captures)
    {
        int end = code.Count - 6;
        if (end < 32) return null;
        bool Op(int k, ILOpCode op) => code[k].Code == op;
        bool Load(int k, int slot) => code[k].LoadsLocal && code[k].Local == slot;
        bool Store(int k, int slot) => code[k].StoresLocal && code[k].Local == slot;
        bool Jump(int k, ILOpCode op, int dest) => Op(k, op) && code[k].Target == code[dest].Pc;
        bool Getter(int k, string name = "TailOrNull") =>
            Op(k, ILOpCode.Call) && world.Resolve(fn.M, MetadataTokens.EntityHandle(code[k].Operand))
                is { HasThis: true, Sig.ParameterTypes.Length: 0 } getter && FSharpMember(getter) &&
            Short(getter.Key) == ListType + "::get_" + name;
        if (code[0].Argument != captures || !Getter(1) || !Jump(2, ILOpCode.Brtrue_s, 7) ||
            code[3].Argument != captures + 1 || !Getter(4) || !Jump(5, ILOpCode.Brtrue_s, end + 4) ||
            !Jump(6, ILOpCode.Br_s, end) || code[7].Argument != captures || !Store(8, 0) ||
            code[9].Argument != captures + 1 || !Getter(10) || !Jump(11, ILOpCode.Brtrue_s, 13) ||
            !Jump(12, ILOpCode.Br_s, end + 2) || code[13].Argument != captures + 1 || !Store(14, 1) ||
            !Load(15, 1) || !Getter(16) || !Store(17, 2) || !Load(18, 0) || !Getter(19) || !Store(20, 3) ||
            !Load(21, 1) || !Getter(22, "HeadOrDefault") || !Store(23, 4) ||
            !Load(24, 0) || !Getter(25, "HeadOrDefault") || !Store(26, 5) ||
            !Op(end, ILOpCode.Ldc_i4_0) || !Op(end + 1, ILOpCode.Ret) ||
            !Op(end + 2, ILOpCode.Ldc_i4_1) || !Op(end + 3, ILOpCode.Ret) ||
            !Op(end + 4, ILOpCode.Ldc_i4_m1) || !Op(end + 5, ILOpCode.Ret)) return null;
        if (captures != 0) throw new Unsupported("List.compareWith with a captured comparison");
        // fsc drops the comparison and its early return for a constant zero.
        int step = end == 32 ? 27 : end - 7;
        if (!Load(step, 3) || !Load(step + 1, 2) ||
            !Op(step + 2, ILOpCode.Starg_s) || code[step + 2].Operand != 1 ||
            !Op(step + 3, ILOpCode.Starg_s) || code[step + 3].Operand != 0 ||
            !Jump(step + 4, ILOpCode.Br_s, 0)) return null;
        if (end == 32) return ListOrder.Equal;
        if (step <= 30 || !Store(step - 3, 6) || !Load(step - 2, 6) ||
            !Jump(step - 1, ILOpCode.Brtrue_s, end - 2) || !Load(end - 2, 6) || !Op(end - 1, ILOpCode.Ret))
            return null;
        return ListComparer(fn, item, code.GetRange(27, step - 30), true)
            ?? throw new Unsupported("List.compareWith needs a supported read-only comparison");
    }

    bool TryListComparison(Callee c, string[] types, State st, Frame f, int pc)
    {
        if (c.HasThis || c.Sig.ReturnType != "Int32") return false;
        bool direct = c.Key == ListCompareWith && FSharpMember(c);
        MethodRef fn;
        string item;
        if (direct)
        {
            if (types is not ["String" or "Int32"]) return false;
            item = types[0];
            var comparer = OptimizedFolder(st.Stack[^3], item, item, "Int32");
            if (comparer == null) return false;
            fn = comparer.Fn;
        }
        else
        {
            if (c.Def is not { M.IsFSharp: true } loop || !MethodName(c.Key).StartsWith("loop@", StringComparison.Ordinal) ||
                c.Sig.ParameterTypes is not [.., var left, var right] || left != right ||
                left is not (ListType + "<String>" or ListType + "<Int32>") || !DirectHelper(c)) return false;
            item = FunctionalTypes(left)[0];
            fn = loop;
        }
        var md = fn.M.R.GetMethodDefinition(fn.H);
        if (md.RelativeVirtualAddress == 0) return false;
        var body = fn.M.Pe.GetMethodBody(md.RelativeVirtualAddress);
        if (body.ExceptionRegions.Length != 0 || Instructions(new Frame { Method = fn, Il = body.GetILReader() }, false)
            is not { Count: > 1 } code || code.Any(x => BodyEdit(fn, x.Pc) != null)) return false;
        if (direct && code[^1].Code != ILOpCode.Ret) return false;
        var order = direct ? ListComparer(fn, item, code[..^1], false)
            : ListComparisonLoop(fn, item, code, c.Sig.ParameterTypes.Length - 2);
        if (order == null) return false;
        CheckElementName(item);
        Val b = PopNumber(st), a = PopNumber(st);
        if (direct) PopNumber(st);
        NumericGuard(st, _s.And(_s.Not(Smt.NullOf(a)), _s.Not(Smt.NullOf(b))),
            "List.compareWith on a null list", f, pc, "System.NullReferenceException");
        if (st.Path.K == false) return true;
        var xs = Indexed(a.List);
        var ys = Indexed(b.List);
        Val Compare(Val x, Val y) => _s.Binary("bvsub", _s.FromCond(_s.Compare("bvsgt", x, y)),
            _s.FromCond(_s.Compare("bvslt", x, y)));
        Val lengthOrder = Compare(xs.Length, ys.Length);
        if (ReferenceEquals(xs, ys) || order == ListOrder.Equal || xs.Length.K == 0 || ys.Length.K == 0)
        {
            st.Stack.Add(lengthOrder);
            return true;
        }
        if (_indices.Count != 0) throw new Unsupported("nested List.compareWith");
        Val CompareItems(Val x, Val y, State state) => order switch
        {
            ListOrder.Ordinal => CompareOrdinal(x, y, state, f),
            ListOrder.ReverseOrdinal => CompareOrdinal(y, x, state, f),
            _ => Compare(x, y)
        };
        if (xs.Prefix is { Present.K: true } one && ys.Prefix is { Present.K: true } two &&
            ReferenceEquals(one.Tail, two.Tail))
        {
            st.Stack.Add(CompareItems(one.Head, two.Head, st));
            return true;
        }
        Val count = _s.Ite(_s.Compare("bvult", xs.Length, ys.Length), xs.Length, ys.Length);
        // A small literal list can have unrelated strings at its indices.
        // Read each directly, without joining their spans under a binder.
        if (count.K is <= ExactItems)
        {
            Val ordered = lengthOrder;
            for (ulong i = count.K.Value; i > 0; i--)
            {
                var at = Smt.Const(i - 1, 32);
                Val comparison = CompareItems(xs.At(at), ys.At(at), st);
                ordered = _s.Ite(_s.NonZero(comparison), comparison, ordered);
            }
            st.Stack.Add(ordered);
            return true;
        }
        string? selector = null;
        Cond found = Quantify(ZeroIndex, count, st, f, true, true, (i, path) =>
        {
            selector = "each_" + i.Smt;
            Val x = xs.At(i), y = ys.At(i);
            return _s.Not(order == ListOrder.Signed ? _s.Compare("=", x, y) : StringsEqual(x, y, st.Mem, path));
        }, firstMatch: true);
        var index = FirstMatchIndex(selector!, found, st, f);
        Val first = xs.At(index), second = ys.At(index);
        var different = st.Fork(pc, _s.And(st.Path, found));
        Val result = CompareItems(first, second, different);
        st.Path = _s.And(st.Path, _s.Or(_s.Not(found), _s.And(different.Path, _s.NonZero(result))));
        st.Stack.Add(_s.Ite(found, result, lengthOrder));
        return true;
    }
}
