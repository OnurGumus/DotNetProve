using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    int _mapping, _readingMap, _recordMaps;

    static bool ListMapCall(Callee c) => !c.HasThis && FSharpMember(c)
        && c.Key == ListMapSignature && c.MethodArgs.Length == 2;

    bool ListTransformation(Callee c, string[] types, State st, Frame f, int pc)
    {
        if (ListMapCall(c))
        {
            Val input = PopNumber(st), fn = PopNumber(st);
            NumericGuard(st, _s.Not(Smt.NullOf(input)), "List.map on a null list", f, pc);
            if (st.Path.K == false) return true;
            ListV source = input.List ?? throw new Unsupported("List.map on an unknown list");
            if (source.Keep != null && f.NoAlloc)
                throw new Unsupported("allocation on a filtered list");
            Allocates(st, "calls " + Short(c.Key), f, pc, _s.Not(_s.NonZero(source.Length)));
            if (source.Length.K == 0)
            {
                st.Stack.Add(ListValue(new(ZeroIndex, _ => ListDefault(types[1]))));
                return true;
            }
            if (_indices.Count > 1 && _readingMap == 0) throw new Unsupported("deeply nested List.map");
            var mapper = new DelegateV(fn, FunctionTarget(fn, types).RequireDefinition());
            if (!MapExpression(mapper.Fn, []))
                throw new Unsupported("List.map requires a read-only element function");
            st.Stack.Add(ListValue(MapList(st, f, pc, source, mapper, types[1])));
            return true;
        }

        bool direct = !c.HasThis && c.ReferencedAssembly == "FSharp.Core" && Short(c.Key) == ListModule + "::ForAll2";
        if (!direct && !ForAllPairLoop(c)) return false;
        if (_indices.Count != 0) throw new Unsupported("nested List.forall2");
        int count = c.Sig.ParameterTypes.Length;
        var args = st.Stack.GetRange(st.Stack.Count - count, count).ToArray();
        st.Stack.RemoveRange(st.Stack.Count - count, count);
        NumericGuard(st, _s.Not(Smt.NullOf(args[^2])), "List.forall2 on a null list", f, pc);
        NumericGuard(st, _s.Not(Smt.NullOf(args[^1])), "List.forall2 on a null list", f, pc);
        if (st.Path.K == false) return true;
        ListV left = Indexed(args[^2].List), right = Indexed(args[^1].List);
        Cond same = _s.Compare("=", left.Length, right.Length);
        Val n = _s.Ite(_s.Compare("bvult", left.Length, right.Length), left.Length, right.Length);
        DelegateV? pair = null;
        if (direct && n.K != 0)
        {
            pair = OptimizedFolder(args[0], types[0], types[1], "Boolean")
                ?? throw new Unsupported("List.forall2 needs a two-argument predicate");
            if (CallbackBody(pair.Fn) == CallbackEffect.Unknown)
                RequireReadOnlyPredicate(pair.Fn, "List.forall2 predicate writes memory");
        }
        Cond Test(Val i, Cond path)
        {
            Val a = left.At(i), b = right.At(i);
            if (pair != null)
                return PredicateResult(Run(pair.Fn, DelegateArgs(pair, a, b), [], path, st.Mem, checks: f.ChecksAt(pc)));
            // Execute the compiler's predicate on exactly one pair. Both
            // tails are then empty, which supplies the neutral result.
            args[^2] = ListValue(new(OneIndex, _ => a));
            args[^1] = ListValue(new(OneIndex, _ => b));
            return PredicateResult(Run(c.RequireDefinition(), args, [], path, st.Mem, checks: f.ChecksAt(pc)));
        }
        Cond result = n.K == 0 ? Cond.True : Quantify(ZeroIndex, n, st, f, false, true, (i, path) =>
        {
            // Literal records can have different list fields at each index.
            if (n.K is not (> 1 and <= ExactItems)) return Test(i, path);
            Cond holds = Cond.False;
            for (ulong k = 0; k < n.K; k++)
            {
                Val at = Smt.Const(k, 32);
                holds = _s.Or(holds, Test(at, _s.And(path, _s.Compare("=", i, at))));
            }
            return holds;
        });
        // An earlier false stops the scan before the mismatch can throw.
        NumericGuard(st, _s.Or(_s.Not(result), same), "List.forall2 reaches different list lengths", f, pc);
        st.Stack.Add(_s.FromCond(result));
        return true;
    }

    ListV MapList(State st, Frame f, int pc, ListV source, DelegateV mapper, string output)
    {
        var memory = st.Mem;
        var checks = f.ChecksAt(pc);
        // A record filter indexes the original heap objects by rank. Read
        // their fields from the map's entry memory, including when two
        // positions refer to the same object. Only scalar results can
        // discard the record's identity.
        Layout? layout = null;
        if (source.Records is { } records)
        {
            layout = LayoutOf(records.Type);
            if (output is not ("Int32" or "String") && !RecordState(output)
                || layout.Fields.Any(field => field.Slot.Kind != 'z' && field.Slot != ScalarSlot("Int32")))
                throw new Unsupported("a record list map requires integer or text fields and an integer, text or record result");
        }
        Val Apply(Val i, Cond path, bool literal = false)
        {
            _mapping++;
            try
            {
                var item = source.At(i);
                if (layout != null)
                {
                    var fields = layout.Fields.ToImmutableDictionary(field => field.Name,
                        field => RecordField(item, new(layout.Type, field.Offset, field.Slot), memory));
                    item = ListRow(layout, fields);
                }
                var returns = Run(mapper.Fn, DelegateArgs(mapper, item), [], path, memory, checks: checks);
                Val? value = null;
                Cond completed = Cond.False;
                foreach (var ret in returns)
                {
                    value = value == null ? ret.RequireValue() : _s.Ite(ret.Path, ret.RequireValue(), value);
                    if (literal) completed = _s.Or(completed, ret.Path);
                }
                // Later literal elements are only evaluated if this one
                // returned. Quantify handles the same prefix for symbolic maps.
                if (literal) st.Path = completed;
                return value ?? ListDefault(output);
            }
            finally { _mapping--; }
        }
        if (source.Keep == null && source.Length.K is > 0 and <= ExactItems)
        {
            var values = new Val[(int)source.Length.K.Value];
            for (int k = 0; k < values.Length; k++)
                values[k] = st.Path.K == false ? ListDefault(output) : Apply(Smt.Const((ulong)k, 32), st.Path, literal: true);
            Val Literal(Val index)
            {
                if (index.K is ulong k && k < (ulong)values.Length) return values[k];
                Val value = values[0];
                for (int j = 1; j < values.Length; j++)
                    value = _s.Ite(_s.Compare("=", index, Smt.Const((ulong)j, 32)), values[j], value);
                return value;
            }
            return new(source.Length, Literal);
        }
        // Map is eager even when the caller only reads Length. Check the
        // complete traversal once, including nested maps and numeric guards.
        if (layout != null)
        {
            // Heap reads cannot be lifted into the SMT quantifier. Check
            // a free valid index and only defer total, guard-free maps.
            var i = _s.Fresh($"recordMap{_recordMaps++}", 32);
            int before = _obligations.Count;
            Apply(i, _s.And(st.Path, _s.Compare("bvult", i, source.Length)));
            if (_obligations.Count != before)
                throw new Unsupported("record list map with a safety obligation");
        }
        else if (_readingMap == 0)
            Quantify(ZeroIndex, source.Length, st, f, false, false, (i, path) =>
            {
                // A filter keeps the original index space. Mapping is eager,
                // but a discarded item never reaches the mapper.
                Apply(i, _s.And(path, source.Keep?.Invoke(i) ?? Cond.True));
                return Cond.True;
            }, filter: true);

        // Rebuild the pure value at the consumer's index with the original
        // memory. Its checks already belong to the eager traversal above.
        Val At(Val i)
        {
            int before = _obligations.Count;
            _readingMap++;
            try { return Apply(i, Cond.True); }
            finally
            {
                _readingMap--;
                _obligations.RemoveRange(before, _obligations.Count - before);
            }
        }
        return new(source.Length, At, source.Keep, TestsIdentity: source.TestsIdentity, MappedFrom: source);
    }

    // In addition to numeric selectors, permit immutable record copies,
    // decimal union construction and another checked List.map. Inspect
    // helper bodies as well, rejecting assumptions, writes and recursion.
    bool MapExpression(MethodRef fn, HashSet<MethodRef> visiting)
    {
        if (!visiting.Add(fn)) return false;
        var m = fn.M;
        int at = m.R.GetMethodDefinition(fn.H).RelativeVirtualAddress;
        if (at == 0 || m.Pe.GetMethodBody(at).ExceptionRegions.Length != 0 ||
            Instructions(new Frame { Method = fn, Il = m.Pe.GetMethodBody(at).GetILReader() }, false) is not { } code)
            return false;
        foreach (var x in code)
        {
            if (x.Code is ILOpCode.Ret or ILOpCode.Tail or ILOpCode.Ldstr or ILOpCode.Isinst or ILOpCode.Castclass
                || x.StoresLocal || SumExpression(m, x) || CallbackCall(m, x) != CallbackEffect.Unknown) continue;
            if (x.Code == ILOpCode.Box && Primitive(m.TypeName(MetadataTokens.EntityHandle(x.Operand))) == "String")
                continue;
            if (x.Code == ILOpCode.Ldsfld && FieldName(m, x.Operand).EndsWith("::@_instance", StringComparison.Ordinal))
                continue;
            if (x.Code is not (ILOpCode.Call or ILOpCode.Newobj)) return false;
            var call = world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
            if (ListMapCall(call) || GenericComparison(call) != null || SingletonCase(call) ||
                FSharpMember(call) && Short(call.Key) is OptionType + "::Some" or OptionType + "::get_None") continue;
            if (call.Def is not { } target) return false;
            string type = DeclaringType(target);
            if (x.Code == ILOpCode.Newobj)
            {
                if (FSharpUnion(type) != null || RecordState(type) && MapRecordConstructor(call, type)) continue;
                return false;
            }
            if (call.HasThis || !MapExpression(target, visiting)) return false;
        }
        visiting.Remove(fn);
        return true;
    }

    bool MappedCase(Callee c, string type, Func<Val> pop, out Val result)
    {
        result = null!;
        if (FSharpUnion(type) is not { } union || union == type) return false;
        var (first, second) = DecimalCases(union, true);
        var copies = new Dictionary<string, int>();
        if (type != first && type != second || c.Sig.ParameterTypes is not ["System.Decimal"]
            || c.Def == null || CctorOf(type) != null ||
            CctorOf(union) != null || !CopiesArguments(c.Def, 1, false, copies, union)
            || copies.Count != 1 || !copies.ContainsKey(LayoutOf(type).Fields[0].Name))
            throw new Unsupported("List.map needs a copying decimal union constructor");
        var tag = new ListCase(first, second, type == second ? Cond.True : Cond.False);
        result = new Val("row", 0, null) { Row = new(LayoutOf(union), pop(), Union: tag) };
        return true;
    }

    // Optimized F# emits a two-cursor loop for List.forall2. Check both
    // empty cases, mismatch exits and the parallel tail update. Between
    // them only the heads and unchanged captures may feed the predicate.
    bool ForAllPairLoop(Callee c)
    {
        if (c.Def is not { M.IsFSharp: true } fn || c.HasThis || c.Sig.ReturnType != "Boolean" ||
            !MethodName(c.Key).StartsWith("loop@", StringComparison.Ordinal)) return false;
        var parameters = c.Sig.ParameterTypes;
        int a = parameters.Length - 2, b = a + 1;
        if (a is < 0 or > 2 || !parameters[a].StartsWith(ListType + "<", StringComparison.Ordinal)
            || !parameters[b].StartsWith(ListType + "<", StringComparison.Ordinal)) return false;
        var m = fn.M;
        int at = m.R.GetMethodDefinition(fn.H).RelativeVirtualAddress;
        if (at == 0 || m.Pe.GetMethodBody(at).ExceptionRegions.Length != 0 ||
            Instructions(new Frame { Method = fn, Il = m.Pe.GetMethodBody(at).GetILReader() }, false) is not { } code)
            return false;
        int back = code.Count - 21, test = back - 5 - 2 * a;
        if (test <= 29) return false;
        bool Op(int k, ILOpCode op) => code[k].Code == op;
        bool Load(int k, int local) => code[k].LoadsLocal && code[k].Local == local;
        bool Store(int k, int local) => code[k].StoresLocal && code[k].Local == local;
        bool Jump(int k, ILOpCode op, int dest) => code[k].Target == code[dest].Pc &&
            (Op(k, op) || op == ILOpCode.Br_s && Op(k, ILOpCode.Br) ||
             op == ILOpCode.Brtrue_s && Op(k, ILOpCode.Brtrue) || op == ILOpCode.Brfalse_s && Op(k, ILOpCode.Brfalse));
        Callee Call(int k) => world.Resolve(m, MetadataTokens.EntityHandle(code[k].Operand));
        bool Getter(int k, string name = "TailOrNull") =>
            Op(k, name == "Length" ? ILOpCode.Callvirt : ILOpCode.Call) &&
            Call(k) is { ReferencedAssembly: "FSharp.Core", HasThis: true, Sig.ParameterTypes.Length: 0 } g &&
            Short(g.Key) == ListType + "::get_" + name;
        bool Mismatch(int k, int arg) =>
            code[k].Argument == arg && code[k + 1].StoresLocal && Op(k + 2, ILOpCode.Ldstr) && Op(k + 3, ILOpCode.Ldstr)
            && Load(k + 4, code[k + 1].Local) && Getter(k + 5, "Length") && Op(k + 6, ILOpCode.Tail)
            && Op(k + 7, ILOpCode.Call) && Call(k + 7) is { ReferencedAssembly: "FSharp.Core" } fail
            && Short(fail.Key) == ListModule + "::differentLengthLists" && Op(k + 8, ILOpCode.Ret);
        // The compiler groups cursor locals by type when the two element
        // types differ. Follow their actual assignments through the loop.
        int left = code[4].Local, right = code[10].Local, tailR = code[19].Local, tailL = code[22].Local;
        if (!new HashSet<int> { left, right, tailL, tailR }.SetEquals([0, 1, 2, 3])) return false;
        if (code[0].Argument != a || !Getter(1) || !Jump(2, ILOpCode.Brfalse_s, 12)
            || code[3].Argument != a || !Store(4, left) || code[5].Argument != b || !Getter(6)
            || !Jump(7, ILOpCode.Brtrue_s, 9) || !Jump(8, ILOpCode.Br_s, back + 12)
            || code[9].Argument != b || !Store(10, right) || !Jump(11, ILOpCode.Br_s, 17)
            || code[12].Argument != b || !Getter(13) || !Jump(14, ILOpCode.Brtrue_s, back + 3)
            || !Op(15, ILOpCode.Ldc_i4_1) || !Op(16, ILOpCode.Ret)
            || !Load(17, right) || !Getter(18) || !Store(19, tailR) || !Load(20, left) || !Getter(21) || !Store(22, tailL)
            || !Load(23, right) || !Getter(24, "HeadOrDefault") || !Store(25, 4)
            || !Load(26, left) || !Getter(27, "HeadOrDefault") || !Store(28, 5)
            || code[test].Code is < ILOpCode.Brfalse_s or > ILOpCode.Blt_un_s || code[test].Target != code[back + 1].Pc
            || !Load(test + a + 1, tailL) || !Load(test + a + 2, tailR) || !Jump(back, ILOpCode.Br_s, 0)
            || !Op(back + 1, ILOpCode.Ldc_i4_0) || !Op(back + 2, ILOpCode.Ret)
            || !Mismatch(back + 3, b) || !Mismatch(back + 12, a)) return false;
        for (int k = 0; k <= b; k++)
            if (k < a && code[test + k + 1].Argument != k ||
                !Op(back - k - 1, ILOpCode.Starg_s) || code[back - k - 1].Operand != k) return false;
        for (int k = 29; k < test; k++)
        {
            var x = code[k];
            if (x.Argument >= a || x.Local >= 0 && x.Local is not (4 or 5)) return false;
            // Short-circuit directly to the tail step or the false return.
            if (x.Target > code[test].Pc && x.Target != code[test + 1].Pc && x.Target != code[back + 1].Pc) return false;
            if (x.Code is ILOpCode.Call or ILOpCode.Callvirt)
            {
                var call = Call(k);
                if (DecimalComparison(call) || ModelledStringMember(call) || ListRead(call) ||
                    CallbackCall(call, x.Code) != CallbackEffect.Unknown ||
                    Op(k, ILOpCode.Call) && !call.HasThis && call.Def is { } target && !WritesMemory(target)) continue;
            }
            if (!x.StoresLocal && !SumExpression(m, x)) return false;
        }
        return true;
    }
}
