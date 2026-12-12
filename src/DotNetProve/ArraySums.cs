using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    static bool SumType(string name) => name is "Int32" or "Int64" or "System.Decimal";

    static bool LinqSumSelector(Callee c) => c.ReferencedAssembly == "System.Linq" && !c.HasThis
        && c.Sig.ReturnType is string t && SumType(t)
        && c.Key == Linq + "Sum(" + LinqSource + ",System.Func`2<!!0," + t + ">)" + t + "`1";

    bool ArraySum(Callee c, string[] types, State st, Frame f, int pc, out bool dies)
    {
        dies = false;
        string result = c.Sig.ReturnType;
        if (c.ReferencedAssembly != "System.Linq" || c.HasThis || !SumType(result)) return false;
        bool by = types.Length == 1 && LinqSumSelector(c);
        if (!by && (types.Length != 0 || c.Key != Linq + "Sum(System.Collections.Generic.IEnumerable`1<" + result + ">)" + result))
            return false;
        string input = by ? types[0] : result;
        var selector = by ? PopNumber(st) : null;
        var source = PopNumber(st);
        NumericGuard(st, _s.Not(Smt.NullOf(source)), "calls System.Linq.Enumerable::Sum on null", f, pc);
        if (st.Path.K == false) return dies = true;
        if (WholeArray(source) is not int region || _regions[region].ArrayOf != ArrayElem(Primitive(input)))
            throw new Unsupported("Sum on a source other than a numeric array");
        if (by && selector.IsNullLiteral)
        {
            Oblige(st, Cond.False, "calls System.Linq.Enumerable::Sum with a null selector", f.Method, pc);
            return dies = true;
        }
        DelegateV d = selector?.Del;
        if (by && (d is null || !d.Fn.Key.EndsWith($"({input}){result}", StringComparison.Ordinal) || !SimpleSelector(d.Fn)))
            throw new Unsupported("Sum requires a read-only numeric selector");
        Slot elem = SlotOf(input);
        Val zero = ZeroScalar(SlotOf(result));
        st.Stack.Add(Sum(st, f, pc, source.Span.Length, zero, (i, path) =>
        {
            Val offset = _s.Binary("bvmul", _s.Resize(i, 64, true), Smt.Const((ulong)source.Span.ElemBytes, 64));
            Val value = LoadScalar(st.Mem, new(region, offset), elem);
            if (!by) return value;
            Val projected = zero;
            foreach (var ret in Run(d.Fn, DelegateArgs(d, value), [], path, st.Mem))
                projected = _s.Ite(ret.Path, ret.Value, projected);
            return projected;
        }));
        return true;
    }

    // Only element-wise expressions. In particular even a captured variable
    // cannot be assigned, and an assumption cannot discard a failing line.
    bool SimpleSelector(MethodRef fn)
    {
        var m = fn.M;
        int at = m.R.GetMethodDefinition(fn.H).RelativeVirtualAddress;
        return at != 0 && Instructions(new Frame { Method = fn, Il = m.Pe.GetMethodBody(at).GetILReader() }, false)
            is { } code && code.All(x => x.Code == ILOpCode.Ret || x.StoresLocal || SumExpression(m, x));
    }

    bool SumExpression(Module m, Instruction x)
    {
        if (x.Code is ILOpCode.Call or ILOpCode.Newobj)
        {
            var c = world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
            return c.ReferencedAssembly is "System.Runtime" or "netstandard" or "System.Private.CoreLib"
                && c.Key.StartsWith("System.Decimal::", StringComparison.Ordinal)
                && (x.Code == ILOpCode.Newobj || !c.HasThis);
        }
        if (x.Code.IsBranch()) return x.Target > x.Pc;
        return x.Code is ILOpCode.Add_ovf or ILOpCode.Add_ovf_un
            or ILOpCode.Mul_ovf or ILOpCode.Mul_ovf_un
            or ILOpCode.Sub_ovf or ILOpCode.Sub_ovf_un
            || x.Code != ILOpCode.Ldftn && PureAnnotation(m, x);
    }

    readonly List<string> _sumTotals = new();

    Val Sum(State st, Frame f, int pc, Val length, Val initial, Func<Val, Cond, Val> item)
    {
        if (_indices.Count != 0)
            throw new Unsupported("a sum inside a quantified predicate");
        // Stay below LINQ's vectorization threshold. With mixed signs,
        // reordering checked additions can change whether they overflow.
        const int exact = 8;
        Cond Has(int i) => _s.Compare("bvult", Smt.Const((ulong)i, 32), length);
        if (Feasible(_s.And(st.Path, Has(exact))))
        {
            if (initial.Number == NumberKind.Decimal)
                throw new Unsupported("decimal sum without a proven length of at most 8");
            return SumBounds(st, f, pc, length, initial.Width, item);
        }
        bool startsAtZero = initial.K == 0 || initial.Number == NumberKind.Decimal
            && !Feasible(_s.And(st.Path, _s.Name($"(distinct {initial} 0)")));
        Val total = initial;
        for (int k = 0; k < exact; k++)
        {
            Cond present = Has(k);
            if (present.K == false) break;
            State line = st.Fork(pc, _s.And(st.Path, present));
            // A constant length already decides membership. For symbolic
            // lengths only prune lines the solver proves absent.
            if (present.K is null && Answer(line.Path, limitMs: 150) == "unsat") break;
            Val value = item(Smt.Const((ulong)k, 32), line.Path);
            Val next = k == 0 && startsAtZero ? value : total.Number == NumberKind.Decimal
                ? DecimalRound($"(+ {total} {value})", "1", line, f, pc)
                : CheckedArithmetic("add", total, value, true, line, f, pc);
            total = _s.Ite(present, next, total);
        }
        return total;
    }

    // For every element x, require n*x to fit. Then every partial sum
    // (even a vector lane) fits. Some pair of elements straddles the mean,
    // so their products bound the total. The two indices are free witnesses:
    // every real total is represented, including zero when the array is empty.
    Val SumBounds(State st, Frame f, int pc, Val n, int width, Func<Val, Cond, Val> item)
    {
        string name = $"sum{_sumTotals.Count}";
        _sumTotals.Add(name);
        int wide = width + 32;
        Val Product(Val i)
        {
            var range = _s.And(st.Path, _s.Compare("bvult", i, n));
            var x = item(i, range);
            return _s.Binary("bvmul", _s.Resize(n, wide, false), _s.Resize(x, wide, true));
        }
        Val a = _s.Fresh(name + "Lo", 32), b = _s.Fresh(name + "Hi", 32);
        _s.SumIndices.AddRange([a.Smt, b.Smt]);
        Val low = Product(a), high = Product(b);
        // Check an arbitrary index before restricting either witness.
        var line = st.Fork(pc, _s.And(st.Path, _s.Compare("bvult", a, n)));
        Oblige(line, _s.Compare("=", low, _s.Resize(_s.Resize(low, width, false), wide, true)),
            "cannot bound every partial sum against overflow", f.Method, pc);
        Val total = _s.Fresh(name, width), t = _s.Resize(total, wide, true);
        Cond valid = _s.And(_s.Compare("bvult", a, n), _s.Compare("bvult", b, n));
        Cond between = _s.And(_s.Compare("bvsle", low, t), _s.Compare("bvsle", t, high));
        Cond empty = _s.And(_s.Not(_s.NonZero(n)), _s.Not(_s.NonZero(total)));
        st.Path = _s.And(st.Path, _s.Or(empty, _s.And(valid, between)));
        return total;
    }
}
