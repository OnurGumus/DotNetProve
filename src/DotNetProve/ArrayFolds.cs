sealed partial class Proof
{
    static bool LinqAggregate(Callee c) => c.ReferencedAssembly == "System.Linq" && !c.HasThis
        && c.Key == Linq + "Aggregate(" + LinqSource + ",!!1,System.Func`3<!!1,!!0,!!1>)!!1`2";

    const string Folder = "Fold(Microsoft.FSharp.Core.FSharpFunc`2<!!1,Microsoft.FSharp.Core.FSharpFunc`2<!!0,!!1>>,!!1,";
    const string ArrayFoldCall = ArrayModule + Folder + "!!0[])!!1`2";
    const string ListFoldCall = ListModule + "::" + Folder + ListType + "<!!0>)!!1`2";

    const string BackFolder = "FoldBack(" + FunctionType + "<!!0," + FunctionType + "<!!1,!!1>>,";
    const string ArrayFoldBackCall = ArrayModule + BackFolder + "!!0[],!!1)!!1`2";
    const string ListFoldBackCall = ListModule + "::" + BackFolder + ListType + "<!!0>,!!1)!!1`2";

    Val ReverseIndex(Val length, Val i) => _s.Binary("bvsub", _s.Binary("bvsub", length, OneIndex), i);

    bool CollectionFold(Callee c, string[] types, State st, Frame f, int pc,
        Func<Callee, Val[], Val?> invoke, out bool dies)
    {
        dies = false;
        bool back = c.Key is ArrayFoldBackCall or ListFoldBackCall;
        bool list = c.Key is ListFoldCall or ListFoldBackCall;
        bool fs = !c.HasThis && (back || list || c.Key == ArrayFoldCall) && FSharpMember(c);
        if (!fs && !LinqAggregate(c)) return false;
        string input = types[0], state = types[1];
        Slot slot = SlotOf(state);
        if (!SumType(state) && state != "Boolean" && !EnumState(slot) && AccumulatorLayout(slot) == null)
            throw new Unsupported("fold accumulator of type " + state);
        var last = PopNumber(st);
        var middle = PopNumber(st);
        var first = PopNumber(st);
        var seed = StoreTo(back ? last : middle, slot);
        var (source, fn) = fs ? (back ? middle : last, first) : (first, last);
        NumericGuard(st, _s.Not(Smt.NullOf(source)), "calls " + Short(c.Key) + " on null", f, pc);
        if (st.Path.K == false) return dies = true;
        ListV items;
        if (fs && list)
            items = source.List ?? throw new Unsupported("fold on an unknown F# list");
        else if (WholeArray(source) is int region && _regions[region].ArrayOf == ArrayElem(input))
        {
            Val length = ReadArrayLength(st, source, f, pc);
            if (st.Path.K == false) return dies = true;
            Slot elem = SlotOf(input);
            items = new(length, i =>
            {
                Val offset = _s.Binary("bvmul", _s.Resize(i, 64, true), Smt.Const((ulong)source.Span!.ElemBytes, 64));
                return ReadArrayItem(st.Mem, new(region, offset), elem);
            });
        }
        else if (!fs)
            items = MutableListItems(st, source, input, "Aggregate", f, pc);
        else
            throw new Unsupported("fold on an unknown array");
        if (back && list && f.NoAlloc)
            throw new Unsupported("List.foldBack may allocate temporary storage");
        if (fn.IsNullLiteral)
        {
            // LINQ validates the delegate up front. F# only dereferences
            // the folder when the first element is processed.
            if (fs)
            {
                NumericGuard(st, _s.Not(_s.NonZero(Indexed(items).Length)),
                    $"invokes a null {(list ? "List" : "Array")}.{(back ? "foldBack" : "fold")} function", f, pc);
                if (st.Path.K == false) return dies = true;
                st.Stack.Add(seed);
                return true;
            }
            Oblige(st, Cond.False, "calls " + Short(c.Key) + " with a null accumulator", f.Method, pc);
            return dies = true;
        }
        var (left, right) = back ? (input, state) : (state, input);
        if (back)
        {
            // Reverse source indices, including the filter decision, while
            // induction still counts the number of steps from zero.
            var original = items;
            Val Reverse(Val i) => ReverseIndex(original.Length, i);
            items = new(original.Length, i => original.At(Reverse(i)),
                original.Keep == null ? null : i => original.Keep(Reverse(i)));
        }
        var target = fs ? FunctionTarget(fn, [left, right, state]) : null;
        // For a concrete short input the caller can observe every write.
        // Run the same calls as the inlined loop, reading the next array
        // element only after the preceding call has updated memory.
        if (target != null && _indices.Count == 0 && _foldAccumulator == null && !EnumState(slot)
            && ScalarAccumulator(slot) && items.Keep == null && items.Length.K is ulong count && count <= ExactItems)
        {
            Val acc = seed;
            for (ulong i = 0; i < count; i++)
            {
                Val item = items.At(Smt.Const(i, 32));
                Val? next = invoke(target, back ? [fn, item, acc] : [fn, acc, item]);
                if (next == null) return dies = true;
                acc = StoreTo(next, slot);
            }
            st.Stack.Add(acc);
            return true;
        }
        DelegateV? d = target == null ? fn.Del : new(fn, target.RequireDefinition());
        if (d is null || !d.Fn.Key.EndsWith($"({left},{right}){state}", StringComparison.Ordinal)
            || !SimpleSelector(d.Fn, slot, callbacks: fs))
            throw new Unsupported("fold requires a read-only accumulator function");
        st.Stack.Add(FoldItems(st, items, slot, seed, (acc, value, path) =>
        {
            Val result = acc;
            var args = back ? DelegateArgs(d, value, acc) : DelegateArgs(d, acc, value);
            var previous = _foldAccumulator;
            _foldAccumulator = slot;
            try
            {
                foreach (var ret in Run(d.Fn, args, [], path, st.Mem, checks: f.ChecksAt(pc)))
                    result = _s.Ite(ret.Path, FoldState(ret.RequireValue(), slot, ret.Mem), result);
                return result;
            }
            finally { _foldAccumulator = previous; }
        }));
        return true;
    }

    DelegateV? OptimizedFolder(Val fn, string state, string input, string? result = null)
    {
        result ??= state;
        string signature = $"({state},{input}){result}";
        DelegateV? d = null;
        if (fn.Clo is { } closure && world.ByKey($"{closure.Type}::Invoke{signature}") is { } invoke)
        {
            // Both F# folds adapt an optimized two-argument closure.
            // An unrelated overload named Invoke is not its implementation.
            var md = invoke.M.R.GetMethodDefinition(invoke.H);
            var owner = invoke.M.R.GetTypeDefinition(md.GetDeclaringType());
            if (invoke.M.TypeName(owner.BaseType) == $"Microsoft.FSharp.Core.OptimizedClosures/FSharpFunc`3<{state},{input},{result}>"
                && (md.Attributes & (System.Reflection.MethodAttributes.Virtual | System.Reflection.MethodAttributes.NewSlot))
                    == System.Reflection.MethodAttributes.Virtual)
                d = new(fn, invoke);
        }
        return d;
    }

    // A filter retains the source indices. Only selected elements can
    // run the folder, including its overflow and division checks.
    Val FoldItems(State st, ListV items, Slot slot, Val seed, Func<Val, Val, Cond, Val> step, Frame? loop = null, bool addProjection = false)
    {
        Val Update(Val acc, Val i, Cond path)
        {
            Cond keep = items.Keep?.Invoke(i) ?? Cond.True;
            Val next = step(acc, items.At(i), _s.And(path, keep));
            return _s.Ite(keep, next, acc);
        }
        if (_indices.Count == 1 && loop != null && slot.Number == NumberKind.Decimal)
            return NestedDecimalFold(st, loop, items, seed, Update, addProjection);
        if (_indices.Count == 0 && loop != null && slot.Number == NumberKind.Decimal && seed.Smt == "0"
            && _quiet == 0 && items.Keep == null && (addProjection || items.Amounts != null)
            && !ShortReduction(st, items.Length)
            && DecimalListFold(st, loop, items, slot, seed, step, addProjection) is { } sum)
            return sum;
        return Fold(st, items.Length, slot, seed, Update);
    }

    readonly List<string> _foldNames = new();

    Val FoldValue(Slot slot)
    {
        string name = $"fold{_foldNames.Count}";
        Val value = FreshScalar(name, slot);
        // FreshDecimal asserts representability on the raw symbol globally.
        // Track an alias used only by the fold so QuestionReach follows
        // actual uses, including later assertions, but ignores those bounds.
        if (slot.Number == NumberKind.Decimal)
            value = _s.DecimalValue(value.Smt);
        _foldNames.Add(value.Smt);
        return _s.Resize(value, slot.StackWidth, slot.Signed);
    }

    // Stay below LINQ Sum's vectorization threshold. With mixed signs,
    // reordering checked additions can change whether they overflow.
    const int ExactItems = 8;

    bool ShortReduction(State st, Val length) =>
        !Feasible(_s.And(st.Path, _s.Compare("bvult", Smt.Const(ExactItems, 32), length)));

    Val ReduceInOrder(State st, Val length, Val seed, Func<Val, Val, Cond, Val> step,
        Func<Cond, bool>? absent = null)
    {
        Val result = seed;
        for (int k = 0; k < ExactItems; k++)
        {
            Val index = Smt.Const((ulong)k, 32);
            Cond present = _s.Compare("bvult", index, length);
            if (present.K == false) break;
            Cond path = _s.And(st.Path, present);
            // A constant length already decides membership. For symbolic
            // lengths only prune lines the solver proves absent.
            if (present.K is null && (absent?.Invoke(path) ?? Answer(path, limitMs: 150) == "unsat")) break;
            result = _s.Ite(present, step(result, index, path), result);
        }
        return result;
    }

    Val Fold(State st, Val n, Slot slot, Val seed, Func<Val, Val, Cond, Val> step)
    {
        if (_indices.Count != 0)
            throw new Unsupported("a fold inside a quantified predicate");
        seed = FoldSeed(st, seed, slot);
        if (ShortReduction(st, n))
            return ReduceInOrder(st, n, seed, step);
        return InductFold(st, n, slot, seed, step);
    }

    List<Func<Val, Val, Cond>> ScalarFacts(Slot slot, Val seed)
    {
        if (EnumState(slot)) return EnumFacts(slot, seed);
        Val zero = ZeroScalar(slot);
        Cond Le(Val x, Val y) => slot.Number == NumberKind.Decimal
            ? _s.Name($"(<= {x} {y})") : _s.Compare("bvsle", x, y);

        // Every candidate holds at (seed, 0) by construction. Bounds
        // relative to zero and the seed capture balances and running extrema.
        var facts = new List<Func<Val, Val, Cond>>
        {
            (x, _) => Le(seed, x),
            (x, _) => Le(x, seed)
        };
        if (seed.K != 0)
        {
            facts.Add((x, _) => _s.Or(Le(zero, x), Le(seed, x)));
            facts.Add((x, _) => _s.Or(Le(x, zero), Le(x, seed)));
        }
        else if (slot.Type != "Boolean")
        {
            // Try each direction separately so conditional counters can
            // keep the upper bound and unconditional ones can prove equality.
            facts.Add((x, k) => Le(x, _s.Resize(k, x.Width, false)));
            facts.Add((x, k) => Le(_s.Resize(k, x.Width, false), x));
            if (seed.Width == 64)
            {
                // A 64-bit total can fit one signed 32-bit amount per
                // element. Both endpoints fit even at Int32.MaxValue items.
                Val Bound(Val k) => _s.Binary("bvshl", _s.Resize(k, 64, false), Smt.Const(31, 64));
                facts.Add((x, k) => Le(x, Bound(k)));
                facts.Add((x, k) => Le(_s.Binary("bvsub", zero, Bound(k)), x));
            }
        }
        return facts;
    }

    Val InductFold(State st, Val n, Slot slot, Val seed, Func<Val, Val, Cond, Val> step)
    {
        var facts = FoldFacts(st, slot, seed);
        Val i = FoldValue(ScalarSlot("Int32")), acc = ArbitraryAccumulator(slot);
        _s.ArrayIndices.Add(i.Smt);
        Cond range = _s.And(st.Path, _s.Compare("bvult", i, n));
        int before = _obligations.Count;
        Val next = CollectReads(st, () => step(acc, i, range), out var reads);
        Val successor = _s.Binary("bvadd", i, Smt.Const(1, 32));
        Cond Invariant(Val x, Val k) => facts.Aggregate(Cond.True, (p, fact) => _s.And(p, fact(x, k)));

        // Drop candidates that fail preservation or time out. Recheck
        // survivors under the weaker premise until the conjunction itself
        // is inductive. No candidate is assumed in its own base case.
        string hints = _s.QuantifierHints();
        // Decimal rounding combines integer arithmetic and bit vectors.
        // Give these preservation checks more time than pure bit vectors.
        int limitMs = _s.MixedTheory ? 5000 : 1000;
        Cond premise;
        while (true)
        {
            premise = Invariant(acc, i);
            Cond path = _s.And(range, premise);
            int removed = facts.RemoveAll(fact =>
                Answer(_s.And(path, _s.Not(fact(next, successor))), limitMs, hints) != "unsat");
            if (removed == 0) break;
        }
        // Safety must hold at every reachable step, even if the result
        // is ignored. Only the proven invariant may restrict these checks.
        for (int k = before; k < _obligations.Count; k++)
            _obligations[k] = _obligations[k] with { Path = _s.And(premise, _obligations[k].Path) };
        UseReductionArrays(st, reads, _ =>
        {
            Val k = FoldValue(ScalarSlot("Int32")), value = ArbitraryAccumulator(slot);
            _s.ArrayIndices.Add(k.Smt);
            Cond present = _s.And(st.Path, _s.Compare("bvult", k, n));
            return step(value, k, _s.And(present, Invariant(value, k)));
        });
        Val final = ArbitraryAccumulator(slot);
        st.Path = _s.And(st.Path, Invariant(final, n));
        return _s.Ite(_s.NonZero(n), final, seed);
    }
}
