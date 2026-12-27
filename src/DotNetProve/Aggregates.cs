sealed partial class Proof
{
    // The running extremum starts at seed. A later winner must actually
    // occur in the range. The universal bound then fixes its value even
    // when several positions tie. An empty suffix leaves seed unchanged.
    (Val Value, Val Key) Extremum(State st, Frame f, ListV items, Val lo, Val seed, bool minimum,
        Val? initialKey = null, Func<Val, Val>? keyAt = null)
    {
        var order = new ScoreOrder(_s, minimum);
        Val seedKey = initialKey ?? seed;
        if (items.Length.K is ulong n && n <= ExactItems)
        {
            for (ulong k = lo.K!.Value; k < n; k++)
            {
                Val i = Smt.Const(k, 32), value = items.At(i), key = keyAt?.Invoke(i) ?? value;
                Cond keep = order.Covers(seedKey, key);
                seed = _s.Ite(keep, seed, value);
                seedKey = _s.Ite(keep, seedKey, key);
            }
            return (seed, seedKey);
        }

        Val index = _s.Fresh($"extreme{_s.ExtremumIndices.Count}", 32);
        _s.ExtremumIndices.Add(index.Smt);
        Cond more = _s.Compare("bvult", lo, items.Length);
        Cond valid = _s.And(_s.Compare("bvule", lo, index), _s.Compare("bvult", index, items.Length));
        Val candidate = items.At(index);
        Val candidateKey = keyAt?.Invoke(index) ?? candidate;
        Cond keepSeed = order.Covers(seedKey, candidateKey);
        Val result = _s.Ite(more, _s.Ite(keepSeed, seed, candidate), seed);
        Val best = keyAt == null ? result : _s.Ite(more, _s.Ite(keepSeed, seedKey, candidateKey), seedKey);
        Cond bound = Quantify(lo, items.Length, st, f, false, false, (i, _) =>
        {
            if (keyAt == null) return order.Covers(result, items.At(i));
            Val key = keyAt(i);
            // MinBy and MaxBy retain the first item with the winning key.
            Cond earlier = _s.And(_s.Not(keepSeed), _s.Compare("bvult", i, index));
            return _s.And(order.Covers(best, key), _s.Not(_s.And(earlier, _s.Compare("=", best, key))));
        });
        st.Path = _s.And(st.Path, _s.And(_s.Or(_s.Not(more), valid), bound));
        return (result, best);
    }

    // A possible failure depending on an abstract result needs a real
    // example. During the witness retry only, require an exact result
    // or a path on which the abstract value is unused.
    readonly List<string> _shortAggregates = new();
    readonly List<Val> _maskedLengths = new();
    readonly List<Val> _meanLengths = new();

    Val AggregateValue(Slot slot, Val length, Val? singleton = null, Cond? masked = null)
    {
        Val result = FoldValue(slot);
        string bound = $"(bvule {length} #x00000001)";
        // For counts and seeded extrema the abstract branch is already
        // unreachable when length <= 1.
        string exact = singleton == null ? bound : $"(and {bound} (= {result} {singleton}))";
        // No length restriction is needed where the exact branch hides
        // the abstract value (no present items, or a known count).
        if (masked != null)
        {
            exact = $"(or {masked.Smt} {exact})";
            if (length.K == null) _maskedLengths.Add(length);
        }
        else if (singleton != null && length.K == null) _meanLengths.Add(length);
        _shortAggregates.Add($"(assert {exact})\n");
        return result;
    }

    string ShortFoldInputs() => SingletonSums() + string.Concat(_shortAggregates);

    // A two-item witness often settles all/none without asking the
    // solver to synthesize a predicate over a very large array.
    IEnumerable<string> AggregateWitnessBounds()
    {
        // Give the floating-point division a concrete divisor before
        // solving. The final retry still admits empty and masked inputs.
        if (_meanLengths.Count != 0)
            yield return string.Concat(_meanLengths.Select(n => $"(assert (= {n} #x00000001))\n"));
        if (_maskedLengths.Count != 0)
            yield return string.Concat(_maskedLengths.Select(n => $"(assert (bvule {n} #x00000002))\n"));
        yield return "";
    }

    // At most Int32.MaxValue Int32 values fit in a signed 64-bit sum.
    // LINQ converts that sum once, unlike F# averageBy float. On longer
    // inputs keep the value abstract and any dependent failure inconclusive.
    Val IntegerAverage(State st, ListV items, Val? divisor = null)
    {
        if (items.Length.K == 1) return ToFloat(items.At(ZeroIndex), 64);
        if (divisor == null && !ShortReduction(st, items.Length))
            return AggregateValue(ScalarSlot("Double"), items.Length, ToFloat(items.At(ZeroIndex), 64));
        Val sum = ReduceInOrder(st, items.Length, Smt.Const(0, 64), (total, i, _) =>
            _s.Binary("bvadd", total, _s.Resize(items.At(i), 64, true)));
        return FloatArithmetic("bvsdiv", ToFloat(sum, 64), ToFloat(divisor ?? items.Length, 64));
    }

    // A missing entry contributes zero to the sum and nothing to the
    // divisor. For extrema replace it with the neutral endpoint. Check
    // presence separately since an actual item can equal that endpoint.
    Val NullableAggregate(State st, Frame f, ListV items, string name)
    {
        bool mean = name == "Average", min = name == "Min";
        Val n = items.Length;
        Cond Present(Val i) => HasNullableValue(items.At(i));
        Val neutral = mean ? ZeroIndex : Smt.Const(min ? 0x7fffffffU : 0x80000000U, 32);
        ListV values = new(n, i =>
        {
            Val packed = items.At(i);
            return _s.Ite(HasNullableValue(packed), CaseBits(packed, 8, 32), neutral);
        });
        if (ShortReduction(st, n))
        {
            Val count = ReduceInOrder(st, n, ZeroIndex, (total, i, _) =>
                _s.Binary("bvadd", total, _s.FromCond(Present(i))));
            Val result = mean ? IntegerAverage(st, values, count)
                : ReduceInOrder(st, n, neutral, (best, i, _) =>
                {
                    Val next = values.At(i);
                    return _s.Ite(_s.Compare(min ? "bvsle" : "bvsge", best, next), best, next);
                });
            return PackNullable(result, _s.NonZero(count));
        }
        Cond any = Quantify(ZeroIndex, n, st, f, true, false, (i, _) => Present(i));
        Val value = mean ? AggregateValue(ScalarSlot("Double"), n, ToFloat(values.At(ZeroIndex), 64), masked: _s.Not(any))
            : Extremum(st, f, values, ZeroIndex, neutral, min).Value;
        return PackNullable(value, any);
    }

    const string WithProjection = "(" + LinqSource + ",System.Func`2<!!0,Int32>)";
    const string WithKey = "(" + LinqSource + ",System.Func`2<!!0,!!1>)!!0`2";
    const string WithTest = "(" + LinqSource + ",System.Func`2<!!0,Boolean>)";

    bool AggregateSelector(Callee c) => !c.HasThis &&
        (c.ReferencedAssembly == "System.Linq" || c.Key == Linq + "Count" + WithTest + "Int32`1" && ZeroEnumerable(c))
        && c.Key is Linq + "MinBy" + WithKey or Linq + "MaxBy" + WithKey
            or Linq + "Min" + WithProjection + "Int32`1" or Linq + "Max" + WithProjection + "Int32`1"
            or Linq + "Average" + WithProjection + "Double`1"
            or Linq + "Count" + WithTest + "Int32`1" or Linq + "LongCount" + WithTest + "Int64`1";

    readonly List<(Val Length, Cond Path, Cond Hit, Val Count)> _matchCounts = new();
    Val? _countIndex;

    // Every predicate has already run, even if the caller ignores the count.
    // Different scans can share an abstract count if their predicates
    // agree at every position. Snapshot the test in the scan's own memory.
    Val CountMatches(State st, Frame f, ListV matches)
    {
        Val n = matches.Length;
        Cond Hit(Val i) => _s.NonZero(matches.At(i));
        if (ShortReduction(st, n))
            return ReduceInOrder(st, n, ZeroIndex, (count, i, _) =>
                _s.Binary("bvadd", count, _s.FromCond(Hit(i))));
        Val index = _countIndex ??= _s.Fresh("countIndex", 32);
        Cond hit = Cond.False;
        Cond any = Quantify(ZeroIndex, n, st, f, true, false, (i, _) => hit = Hit(i),
            lift: (q, lift) => hit = _s.Name($"(let (({q} {index})) {lift(hit.Smt)})"));
        foreach (var prior in _matchCounts)
        {
            if (prior.Length.Smt != n.Smt) continue;
            Cond differs = _s.Name($"(distinct {prior.Hit.Smt} {hit.Smt})");
            Cond mismatch = _s.And(_s.Compare("bvult", index, n), differs);
            if (Answer(_s.And(st.Path, _s.Or(_s.Not(prior.Path), mismatch)), limitMs: 150) == "unsat")
                return prior.Count;
        }
        Cond all = Quantify(ZeroIndex, n, st, f, false, false, (i, _) => Hit(i));
        Val count = AggregateValue(ScalarSlot("Int32"), n, masked: _s.Or(all, _s.Not(any)));
        Cond between = _s.And(_s.NonZero(count), _s.Compare("bvult", count, n));
        Val result = _s.Ite(all, n, _s.Ite(any, _s.Ite(between, count, OneIndex), ZeroIndex));
        _matchCounts.Add((n, st.Path, hit, result));
        return result;
    }

    string? AggregateElement(Callee c, string[] types)
    {
        const string ints = "(System.Collections.Generic.IEnumerable`1<Int32>)";
        const string optional = "(System.Collections.Generic.IEnumerable`1<" + NullableInt + ">)";
        const string sequence = "(" + LinqSource + ")";
        return (types, c.Key) switch
        {
            ([], Linq + "Min" + ints + "Int32" or Linq + "Max" + ints + "Int32"
                or Linq + "Average" + ints + "Double") => "Int32",
            ([], Linq + "Min" + optional + NullableInt or Linq + "Max" + optional + NullableInt
                or Linq + "Average" + optional + NullableType + "<Double>") => NullableInt,
            (["Int32" or NullableInt], Linq + "Min" + sequence + "!!0`1" or Linq + "Max" + sequence + "!!0`1"
                or Linq + "Count" + sequence + "Int32`1" or Linq + "LongCount" + sequence + "Int64`1") => types[0],
            (["Int32"] or ["Int32", "Int32"], _) when AggregateSelector(c) && c.Sig.GenericParameterCount == types.Length => "Int32",
            _ => null
        };
    }

    bool NumericAggregate(Callee c, string[] types, State st, Frame f, int pc, out bool dies)
    {
        dies = false;
        if (c.HasThis) return false;
        const string span = "(System.ReadOnlySpan`1<!!0>)!!0`1";
        bool memory = types is ["Int32" or NullableInt] && c.Key is "System.MemoryExtensions::Min" + span
            or "System.MemoryExtensions::Max" + span;
        bool callback = AggregateSelector(c);
        if (memory) RequireFrameworkMember(c);
        else if (ZeroEnumerable(c))
        {
            // Only integer arrays. Zero may allocate an enumerator even for Max.
            if (f.NoAlloc || TracksExceptions(f, pc) ||
                c.Key != Linq + "Max(System.Collections.Generic.IEnumerable`1<Int32>)Int32" &&
                c.Key != Linq + "Count" + WithTest + "Int32`1") return false;
            if (WholeArray(st.Stack[callback ? ^2 : ^1]) is not int array ||
                _regions[array].ArrayOf != ArrayElem("Int32")) return false;
        }
        else if (c.ReferencedAssembly != "System.Linq" || !DefinedBy(c, "System.Linq")) return false;
        string? element = memory ? types[0] : AggregateElement(c, types);
        if (element == null) return false;
        if (_indices.Count != 0) throw new Unsupported("an aggregate inside a quantified predicate");

        Val? selector = callback ? PopNumber(st) : null;
        Val source = PopNumber(st);
        string name = MethodName(c.Key);
        bool count = name is "Count" or "LongCount";
        if (f.NoAlloc && (callback || name == "LongCount" || !memory && element == NullableInt && !count))
            throw new Unsupported("enumerator allocation in " + name);
        ListV items;
        if (memory)
        {
            if (source.Span is not { } data || data.ElemBytes != ArraySlot(element).ElemBytes)
                throw new Unsupported("an unknown span in " + name);
            UseSpan(st, data, f.Method, pc);
            items = new(data.Length, i => ElementOf(st, data, i));
        }
        else
        {
            NumericGuard(st, _s.Not(Smt.NullOf(source)), "calls " + Short(c.Key) + " on null", f, pc,
                "System.ArgumentNullException");
            if (st.Path.K == false) return dies = true;
            if (selector is { IsNullLiteral: true })
            {
                NumericGuard(st, Cond.False, "calls " + Short(c.Key) + " with a null selector", f, pc,
                    "System.ArgumentNullException");
                return dies = true;
            }
            if (WholeArray(source) is int region && _regions[region].ArrayOf == ArrayElem(element))
                items = new(ReadArrayLength(st, source, f, pc), i => ElementOf(st, source.Span!, i));
            else if (element == NullableInt)
                throw new Unsupported("nullable LINQ aggregates require an integer array");
            else
                items = MutableListItems(st, source, "Int32", count && !callback ? "get_Count" : name, f, pc);
        }
        if (!count && element == NullableInt)
        {
            st.Stack.Add(NullableAggregate(st, f, items, name));
            return true;
        }
        if (!count)
        {
            NumericGuard(st, _s.NonZero(items.Length), "calls " + Short(c.Key) + " on an empty collection",
                f, pc, "System.InvalidOperationException");
            if (st.Path.K == false) return dies = true;
        }
        ListV? keys = null;
        if (callback && items.Length.K != 0)
        {
            string output = count ? "Boolean" : "Int32";
            if (selector?.Del is not { } d || !d.Fn.Key.EndsWith("(Int32)" + output, StringComparison.Ordinal)
                || !SimpleSelector(d.Fn, integerAbs: true))
                throw new Unsupported(name + " requires a read-only integer selector");
            if (TracksExceptions(f, pc)) throw new Unsupported("exception handling inside a LINQ selector");
            ListV mapped = MapList(st, f, pc, items, d, output);
            if (count || name is "MinBy" or "MaxBy") keys = mapped;
            else items = mapped;
        }
        if (count)
        {
            Val length = keys == null ? items.Length : CountMatches(st, f, keys);
            st.Stack.Add(name == "LongCount" ? _s.Resize(length, 64, false) : length);
        }
        else if (name == "Average") st.Stack.Add(IntegerAverage(st, items));
        else st.Stack.Add(Extremum(st, f, items, ZeroIndex, items.At(ZeroIndex), name is "Min" or "MinBy",
            keys?.At(ZeroIndex), keys?.At).Value);
        return true;
    }
}
