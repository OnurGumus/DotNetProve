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
        if (WholeArray(source) is not int region || _regions[region].ArrayOf != ArrayElem(input))
            throw new Unsupported("Sum on a source other than a numeric array");
        Val length = ReadArrayLength(st, source, f, pc);
        if (st.Path.K == false) return dies = true;
        if (selector is { IsNullLiteral: true })
        {
            Oblige(st, Cond.False, "calls System.Linq.Enumerable::Sum with a null selector", f.Method, pc);
            return dies = true;
        }
        DelegateV? d = selector?.Del;
        if (by && (d is null || !d.Fn.Key.EndsWith($"({input}){result}", StringComparison.Ordinal) || !SimpleSelector(d.Fn)))
            throw new Unsupported("Sum requires a read-only numeric selector");
        Slot elem = SlotOf(input);
        Val zero = ZeroScalar(SlotOf(result));
        st.Stack.Add(Sum(st, f, pc, length, zero, (i, path) =>
        {
            Val offset = _s.Binary("bvmul", _s.Resize(i, 64, true), Smt.Const((ulong)source.Span!.ElemBytes, 64));
            Val value = ReadArrayItem(st.Mem, new(region, offset), elem);
            if (d is null) return value;
            Val projected = zero;
            foreach (var ret in Run(d.Fn, DelegateArgs(d, value), [], path, st.Mem))
                projected = _s.Ite(ret.Path, ret.RequireValue(), projected);
            return projected;
        }));
        return true;
    }

    // Only element-wise expressions. In particular even a captured variable
    // cannot be assigned, and an assumption cannot discard a failing line.
    bool SimpleSelector(MethodRef fn, Slot? accumulator = null, bool transition = false, bool callbacks = false,
        bool integerAbs = false)
    {
        var m = fn.M;
        int at = m.R.GetMethodDefinition(fn.H).RelativeVirtualAddress;
        bool switches = transition || EnumState(accumulator);
        return at != 0 && Instructions(new Frame { Method = fn, Il = m.Pe.GetMethodBody(at).GetILReader() }, annotated: false, forwardSwitches: switches)
            is { } code && code.All(x => InstructionEffects.FoldControl((int)x.Code) || x.StoresLocal
                || integerAbs && IntegerAbs(m, x)
                || callbacks && (x.Code == ILOpCode.Tail || CallbackCall(m, x) != CallbackEffect.Unknown)
                || (accumulator == null ? SumExpression(m, x) : FoldExpression(m, x, accumulator) || StructUpdate(fn, x, accumulator)));
    }

    bool SumExpression(Module m, Instruction x)
    {
        if (RowRead(m, x)) return true;
        // Roslyn emits decimal literals such as 0m as static constants.
        if (x.Code == ILOpCode.Ldsfld)
            return FieldName(m, x.Operand) is "System.Decimal::Zero" or "System.Decimal::One"
                or "System.Decimal::MinusOne" or "System.Decimal::MinValue" or "System.Decimal::MaxValue";
        if (x.Code is ILOpCode.Call or ILOpCode.Newobj)
        {
            var c = world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
            if (ConvertsIntegerToDecimal(c)) return true;
            return c.ReferencedAssembly is "System.Runtime" or "netstandard" or "System.Private.CoreLib"
                && c.Key.StartsWith("System.Decimal::", StringComparison.Ordinal)
                && (x.Code == ILOpCode.Newobj || !c.HasThis);
        }
        if (x.Code.IsBranch()) return x.Target > x.Pc;
        return IlRules.CheckedArithmetic((int)x.Code)
            || x.Code != ILOpCode.Ldftn && PureAnnotation(m, x);
    }

    readonly List<string> _sumTotals = new();

    Val Sum(State st, Frame f, int pc, Val length, Val initial, Func<Val, Cond, Val> item)
    {
        if (_indices.Count != 0)
            throw new Unsupported("a sum inside a quantified predicate");
        if (!ShortReduction(st, length))
        {
            if (initial.Number == NumberKind.Decimal)
                throw new Unsupported($"decimal sum without a proven length of at most {ExactItems}");
            return SumBounds(st, f, pc, length, initial.Width, item);
        }
        bool startsAtZero = initial.K == 0 || initial.Number == NumberKind.Decimal
            && !Feasible(_s.And(st.Path, _s.Name($"(distinct {initial} 0)")));
        return ReduceInOrder(st, length, initial, (total, index, path) =>
        {
            Val value = item(index, path);
            if (index.K == 0 && startsAtZero) return value;
            State line = st.Fork(pc, path);
            Val sum = total.Number == NumberKind.Decimal
                ? DecimalRound($"(+ {total} {value})", "1", line, f, pc)
                : CheckedArithmetic("add", total, value, true, line, f, pc);
            // Only inputs that reached this element need a successful add.
            // Shorter arrays keep their previous total and continuation.
            if (line.Path != path)
                st.Path = _s.And(st.Path, _s.Or(_s.Not(path), line.Path));
            return sum;
        });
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
        var (low, high) = CollectReads(st, () => (Product(a), Product(b)), out var reads);
        // The two mean bounds constrain their indices. Reads anywhere
        // in the projection need independent, unconstrained indices.
        UseReductionArrays(st, reads, region =>
        {
            Val k = _s.Fresh($"{name}Read{region}", 32);
            _s.SumIndices.Add(k.Smt);
            return item(k, _s.And(st.Path, _s.Compare("bvult", k, n)));
        });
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
