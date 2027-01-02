using System.Collections.Immutable;

// A deferred Where and Select chain over an integral array. LINQ reads the
// array when a consumer enumerates the chain, so only the source reference
// and the callbacks are kept here.
sealed record LinqQuery(Val Source, string Element, string Output, ImmutableArray<LinqStage> Stages);
sealed record LinqStage(bool Filter, DelegateV Callback, string Output);

sealed partial class Proof
{
    const string WhereSignature = "(" + LinqSource + ",System.Func`2<!!0,Boolean>)" + LinqSource + "`1";
    const string SelectSignature = "(" + LinqSource + ",System.Func`2<!!0,!!1>)System.Collections.Generic.IEnumerable`1<!!1>`2";

    static bool LinqStageCall(Callee c) => c.ReferencedAssembly == "System.Linq" && !c.HasThis
        && c.Key is Linq + "Where" + WhereSignature or Linq + "Select" + SelectSignature;

    bool LinqScalar(string type) => TrySlotOf(type) is { Kind: 's', Number: NumberKind.Bits, Bits: <= 64 };

    // Creating a stage checks its arguments and allocates. It neither reads
    // the source nor runs the callback.
    bool LinqDeferred(Callee c, string[] types, State st, Frame f, int pc, out bool dies)
    {
        dies = false;
        if (!LinqStageCall(c)) return false;
        bool filter = MethodName(c.Key) == "Where";
        string output = filter ? "Boolean" : types[1];
        Val callback = PopNumber(st), source = PopNumber(st);
        NumericGuard(st, _s.Not(Smt.NullOf(source)), "calls " + Short(c.Key) + " on null", f, pc, "System.ArgumentNullException");
        if (st.Path.K == false) return dies = true;
        if (callback.IsNullLiteral)
        {
            NumericGuard(st, Cond.False, "calls " + Short(c.Key) + (filter ? " with a null predicate" : " with a null selector"),
                f, pc, "System.ArgumentNullException");
            return dies = true;
        }
        if (callback.Del is not { } d || !d.Fn.Key.EndsWith($"({types[0]}){output}", StringComparison.Ordinal))
            throw new Unsupported($"{Short(c.Key)} with a callback not made here");
        if (!LinqScalar(types[0]) || !LinqScalar(output))
            throw new Unsupported(Short(c.Key) + " on values other than integers, bools and enums");
        RequireReadOnlyPredicate(d.Fn, "a LINQ callback that writes memory");
        var query = source.Query;
        if (query == null)
        {
            if (WholeArray(source) is not int region || _regions[region].ArrayOf != ArrayElem(types[0]))
                throw new Unsupported(Short(c.Key) + " on a source other than an integral array");
            query = new(source, types[0], types[0], []);
        }
        else if (query.Output != types[0]) throw new Unsupported(Short(c.Key) + " on a converted sequence");
        Allocates(st, "calls " + Short(c.Key), f, pc);
        st.Stack.Add(new Val("query", 0, null)
        {
            Query = query with
            {
                Output = filter ? query.Output : output,
                Stages = query.Stages.Add(new(filter, d, output))
            }
        });
        return true;
    }

    // One element as the chain's iterators visit it: each callback runs only
    // when the filters before it let the element through.
    (Cond Passes, Val Value) RunStages(LinqQuery query, Val index, Cond range, State st, Frame f, int pc)
    {
        var source = query.Source.Span!;
        Val offset = _s.Binary("bvmul", _s.Resize(index, 64, true), Smt.Const((ulong)source.ElemBytes, 64));
        Val value = ReadArrayItem(st.Mem, new(source.Mem, offset), SlotOf(query.Element));
        Cond passes = Cond.True;
        foreach (var stage in query.Stages)
        {
            Cond path = _s.And(range, passes);
            if (stage.Filter)
            {
                passes = _s.And(passes, Predicate(stage.Callback, value, path, st, f, pc));
                continue;
            }
            Val mapped = ZeroScalar(SlotOf(stage.Output));
            foreach (var ret in Run(stage.Callback.Fn, DelegateArgs(stage.Callback, value), [], path, st.Mem, checks: f.ChecksAt(pc)))
                mapped = _s.Ite(ret.Path, ret.RequireValue(), mapped);
            value = mapped;
        }
        return (passes, value);
    }

    bool LinqConsumer(Callee c, string[] types, State st, Frame f, int pc, out bool dies)
    {
        dies = false;
        if (c.HasThis || c.ReferencedAssembly != "System.Linq") return false;
        bool sum = c.Key is Linq + "Sum(System.Collections.Generic.IEnumerable`1<Int32>)Int32"
            or Linq + "Sum(System.Collections.Generic.IEnumerable`1<Int64>)Int64";
        bool test = LinqPredicate(c) || c.Key is Linq + "Count" + WithTest + "Int32`1" or Linq + "LongCount" + WithTest + "Int64`1";
        bool plain = c.Key is Linq + "Any(" + LinqSource + ")Boolean`1" or Linq + "Count(" + LinqSource + ")Int32`1"
            or Linq + "LongCount(" + LinqSource + ")Int64`1";
        bool toArray = c.Key == Linq + "ToArray(" + LinqSource + ")!!0[]`1";
        int at = st.Stack.Count - (test ? 2 : 1);
        if (at < 0 || st.Stack[at].Query is not { } query) return false;
        string name = MethodName(c.Key);
        if (!sum && !test && !plain && !toArray) throw new Unsupported("LINQ " + name + " on a deferred query");
        if (_indices.Count != 0) throw new Unsupported("a LINQ query inside a quantified predicate");
        if (f.NoAlloc) throw new Unsupported("enumerator allocation in " + name);
        if (TracksExceptions(f, pc)) throw new Unsupported("exception handling around a LINQ query");
        if (!sum && query.Output != types[0]) throw new Unsupported("LINQ " + name + " on a converted sequence");

        DelegateV? last = null;
        if (test)
        {
            Val callback = st.Stack[^1];
            if (callback.IsNullLiteral)
            {
                Oblige(st, Cond.False, "calls " + Short(c.Key) + " with a null predicate", f.Method, pc);
                return dies = true;
            }
            if (callback.Del is not { } d || !d.Fn.Key.EndsWith($"({types[0]})Boolean", StringComparison.Ordinal))
                throw new Unsupported("an array predicate not made here");
            RequireReadOnlyPredicate(d.Fn, "an array predicate that writes memory");
            last = d;
        }
        st.Stack.RemoveRange(at, st.Stack.Count - at);
        Val length = ReadArrayLength(st, query.Source, f, pc);
        if (st.Path.K == false) return dies = true;

        // Whether element i passes every filter and the consumer's test.
        Cond Hit(Val i, Cond range)
        {
            var (passes, value) = RunStages(query, i, range, st, f, pc);
            return last == null ? passes : _s.And(passes, Predicate(last, value, _s.And(range, passes), st, f, pc));
        }
        switch (name)
        {
            case "All":
                st.Stack.Add(_s.FromCond(Quantify(ZeroIndex, length, st, f, false, true, (i, range) =>
                {
                    var (passes, value) = RunStages(query, i, range, st, f, pc);
                    return _s.Or(_s.Not(passes), Predicate(last!, value, _s.And(range, passes), st, f, pc));
                })));
                return true;
            case "Any":
                int checks = _obligations.Count;
                st.Stack.Add(_s.FromCond(Quantify(ZeroIndex, length, st, f, true, true, Hit)));
                // .NET can answer Any() from the length without running a selector.
                if (last == null && _obligations.Count != checks && query.Stages.Any(s => !s.Filter))
                    throw new Unsupported("Any() after a selector that can throw");
                return true;
            case "Count" or "LongCount":
                // These visit every element. Check the callbacks once, then
                // count the matches by position.
                Quantify(ZeroIndex, length, st, f, false, false, (i, range) => { Hit(i, range); return Cond.True; }, filter: true);
                var memory = st.Mem;
                Val count = CountMatches(st, f, new(length, i => Unchecked(() =>
                    _s.FromCond(Hit(i, Cond.True)))));
                if (memory != st.Mem) throw new Unsupported("a LINQ count that writes memory");
                st.Stack.Add(name == "LongCount" ? _s.Resize(count, 64, false) : count);
                return true;
            case "Sum":
                Slot total = SlotOf(c.Sig.ReturnType);
                if (query.Output != c.Sig.ReturnType) throw new Unsupported("LINQ Sum on a converted sequence");
                Val zero = ZeroScalar(total);
                st.Stack.Add(Sum(st, f, pc, length, zero, (i, range) =>
                {
                    var (passes, value) = RunStages(query, i, range, st, f, pc);
                    return _s.Ite(passes, value, zero);
                }));
                return true;
            default:
                // A filter's surviving elements have no closed form by index.
                if (query.Stages.Any(s => s.Filter)) throw new Unsupported("LINQ ToArray after Where");
                throw new Unsupported("LINQ ToArray on a deferred query");
        }
    }

    // Evaluate an expression whose checks were already made elsewhere.
    Val Unchecked(Func<Val> value)
    {
        int before = _obligations.Count;
        try { return value(); }
        finally { _obligations.RemoveRange(before, _obligations.Count - before); }
    }
}
