sealed partial class Proof
{
    // A filter retains the original index space. Its selector includes both
    // the source range and all earlier filters. An unfiltered list has only
    // the range, including a singleton whose length became conditional.
    Cond SelectedAt(ListV list, Val i) =>
        _s.And(_s.Compare("bvult", i, list.Length), list.Keep?.Invoke(i) ?? Cond.True);

    // String identity can distinguish two structurally equal records.
    // In that case matching by index is sufficient but not necessary.
    int _stringIdentityTests;
    static bool SameFilterSource(ListV a, ListV b) =>
        ReferenceEquals(a.At, b.At) && !a.TestsIdentity && !b.TestsIdentity;

    Cond Subsequence(ListV required, ListV result, State st, Frame f)
    {
        if (required.Length.K == 0) return Cond.True;
        Cond holds;
        if (result.Length.K == 0)
            holds = required.Keep == null ? _s.Not(_s.NonZero(required.Length))
                : _s.Not(Quantify(ZeroIndex, required.Length, st, f, true, false, (i, _) => required.Keep(i)));
        else if (SameFilterSource(required, result))
        {
            // Extra matches are allowed. Both selectors are pure functions
            // of the same source values, so equal occurrences are retained
            // together and each required index has its own match.
            holds = Quantify(ZeroIndex, required.Length, st, f, false, false,
                (i, _) => _s.Or(_s.Not(SelectedAt(required, i)), SelectedAt(result, i)));
        }
        else return CompareFilteredElements(required, result, st, f, subsequence: true);

        if (holds.K == null) _filterChecks[holds.Smt] = (required, result, true);
        return holds;
    }

    Cond FilterEqual(ListV expected, Cond any, Val result, State st, Frame f)
    {
        if (result.IsNullLiteral) return Cond.False;
        var actual = result.List ?? throw new Unsupported("IsFilterOf with an unknown result");
        Cond present = _s.Not(Smt.NullOf(result));
        if (actual.Length.K == 0) return _s.And(present, _s.Not(any));
        if (expected.Length.K == 0)
        {
            Cond nonempty = actual.Keep == null ? _s.NonZero(actual.Length)
                : Quantify(ZeroIndex, actual.Length, st, f, true, false, (i, _) => actual.Keep(i));
            return _s.And(present, _s.Not(nonempty));
        }

        // Only List.filter preserves the same element accessor. Matching
        // each decision on that source preserves order and multiplicity.
        // A reverse, append or different input must compare actual values.
        if (SameFilterSource(expected, actual))
        {
            Val n = expected.Length == actual.Length ? expected.Length
                : _s.Ite(_s.Compare("bvult", actual.Length, expected.Length), expected.Length, actual.Length);
            return _s.And(present, Quantify(ZeroIndex, n, st, f, false, false,
                (i, _) => _s.Name($"(= {SelectedAt(expected, i).Smt} {SelectedAt(actual, i).Smt})")));
        }
        return _s.And(present, CompareFilteredElements(expected, actual, st, f));
    }

    // The per-index test relies on equal values giving the same answer
    // to the predicate. A user-defined equality might ignore a field.
    void CheckFilterEquality(string type, string operation, bool field = false)
    {
        if (Primitive(type) == "Decimal") return;
        if ((!field && RecordState(type)) || FSharpUnion(type) == type)
        {
            var (m, h) = world.Types[type]!.Value;
            var attributes = m.R.GetTypeDefinition(h).GetCustomAttributes();
            if (m.Has(attributes, "CustomEqualityAttribute") || m.Has(attributes, "ReferenceEqualityAttribute")
                || m.Has(attributes, "NoEqualityAttribute"))
                throw new Unsupported(operation + " requires structural equality on " + type);
            if (FSharpUnion(type) == type) DecimalCases(type, true);
            else
                foreach (var (_, _, slot) in ListRecord(type).Fields)
                {
                    if (slot.Kind == 'l') CheckFilterEquality(FunctionalTypes(slot.RequireType())[0], operation, field: true);
                    if (slot.Number == NumberKind.Float) throw new Unsupported(operation + " with floating-point fields");
                }
            return;
        }
        FunctionalScalar(type);
    }

    // In separate index spaces, rank retained elements from zero. Exact
    // filters match equal ranks. A subsequence may skip result elements.
    Cond CompareFilteredElements(ListV expected, ListV actual, State st, Frame f, bool subsequence = false)
    {
        string operation = subsequence ? "IsSubsequenceOf" : "IsFilterOf";
        if (!ShortReduction(st, expected.Length) || !ShortReduction(st, actual.Length))
            throw new Unsupported($"{operation} needs a common source or lengths of at most {ExactItems}");

        (Val Count, List<(Val Rank, Cond Keep, Val Item)> Items) Positions(ListV list)
        {
            Val count = ZeroIndex;
            var items = new List<(Val, Cond, Val)>();
            for (ulong k = 0; k < ExactItems; k++)
            {
                if (list.Length.K <= k) break;
                Val i = Smt.Const(k, 32);
                if (list.Length.K == null && Answer(_s.And(st.Path, _s.Compare("bvult", i, list.Length)), 150) == "unsat")
                    break;
                Cond keep = SelectedAt(list, i);
                items.Add((count, keep, list.At(i)));
                count = _s.Binary("bvadd", count, _s.Ite(keep, OneIndex, ZeroIndex));
            }
            return (count, items);
        }

        var left = Positions(expected);
        var right = Positions(actual);
        if (subsequence)
        {
            // Greedily consume the next required rank at the first matching
            // retained element. Each result position advances at most once.
            Val matched = ZeroIndex;
            foreach (var y in right.Items)
            {
                Cond advance = Cond.False;
                foreach (var x in left.Items)
                {
                    Cond next = _s.And(_s.And(x.Keep, y.Keep), _s.Compare("=", x.Rank, matched));
                    if (next.K != false)
                        advance = _s.Or(advance, _s.And(next, Same(x.Item, y.Item)));
                }
                matched = _s.Binary("bvadd", matched, _s.Ite(advance, OneIndex, ZeroIndex));
            }
            return _s.Compare("=", matched, left.Count);
        }
        Cond equal = _s.Compare("=", left.Count, right.Count);
        foreach (var x in left.Items)
        foreach (var y in right.Items)
        {
            Cond pair = _s.And(_s.And(x.Keep, y.Keep), _s.Compare("=", x.Rank, y.Rank));
            if (pair.K != false)
                equal = _s.And(equal, _s.Or(_s.Not(pair), Same(x.Item, y.Item)));
        }
        return equal;

        Cond Same(Val x, Val y)
        {
            if (ReferenceEquals(x, y)) return Cond.True;
            Cond nx = Smt.NullOf(x), ny = Smt.NullOf(y);
            if (nx.K == true || ny.K == true) return _s.And(nx, ny);
            if (x.Span != null || y.Span != null)
                return StringsEqual(x, y, st.Mem, st.Path);
            // Joins retain the live branch's payload even on the null
            // branch. Only compare those payloads when both are present.
            return _s.Or(_s.And(nx, ny), _s.And(_s.Not(_s.Or(nx, ny)), SameContents(x, y)));
        }

        Cond SameContents(Val x, Val y)
        {
            if (x.List is { } a && y.List is { } b)
            {
                Indexed(a);
                Indexed(b);
                Cond lengths = _s.Compare("=", a.Length, b.Length);
                if (lengths.K == false || a.Length.K == 0) return lengths;
                if (a.Length.K is <= ExactItems && a.Length.K == b.Length.K)
                {
                    for (ulong k = 0; k < a.Length.K; k++)
                        lengths = _s.And(lengths, Same(a.At(Smt.Const(k, 32)), b.At(Smt.Const(k, 32))));
                    return lengths;
                }
                return _s.And(lengths, Quantify(ZeroIndex, a.Length, st, f, false, false,
                    (i, _) => Same(a.At(i), b.At(i))));
            }
            if (x.Row?.Members is { } xs && y.Row?.Members is { } ys)
            {
                Cond fields = Cond.True;
                foreach (var (key, value) in xs)
                    fields = _s.And(fields, Same(value, ys[key]));
                return fields;
            }
            if (x.Row?.Union is { } u && y.Row?.Union is { } v)
                return _s.And(_s.Name($"(= {u.Tag.Smt} {v.Tag.Smt})"), Same(x.Row.Fields, y.Row.Fields));
            // A list input carries a symbolic tag. A constructed case has
            // an exact runtime type and stores its amount in the heap.
            if (y.Row?.Union != null) (x, y) = (y, x);
            if (x.Row?.Union is { } cases && y.Ref is { Offset.K: 0 } concrete
                && _regions[concrete.Mem] is { Exact: true, Fields: { } layout }
                && (layout.Type == cases.First || layout.Type == cases.Second)
                && layout.Fields is [{ Slot.Number: NumberKind.Decimal } amount])
            {
                Cond tag = layout.Type == cases.First ? _s.Not(cases.Tag) : cases.Tag;
                Val offset = Smt.Const((ulong)amount.Offset, 64);
                return _s.And(tag, Same(x.Row.Fields, LoadScalar(st.Mem, new(concrete.Mem, offset), amount.Slot)));
            }
            // Concrete union constructors allocate their case objects.
            // Compare the case first, then the one decimal payload.
            if (x.Ref is { Offset.K: 0 } xr && y.Ref is { Offset.K: 0 } yr
                && _regions[xr.Mem] is { Exact: true, Fields: { } xl }
                && _regions[yr.Mem] is { Exact: true, Fields: { } yl }
                && FSharpUnion(xl.Type) is { } union && FSharpUnion(yl.Type) == union
                && xl.Fields is [{ Slot.Number: NumberKind.Decimal } payload])
            {
                if (xl.Type != yl.Type) return Cond.False;
                Val offset = Smt.Const((ulong)payload.Offset, 64);
                return Same(LoadScalar(st.Mem, new(xr.Mem, offset), payload.Slot),
                    LoadScalar(st.Mem, new(yr.Mem, offset), payload.Slot));
            }
            if (x.Width > 0 && x.Width == y.Width && x.Number == y.Number && x.Number != NumberKind.Float)
                return _s.Compare("=", x, y);
            throw new Unsupported(operation + " with unsupported element equality");
        }
    }
}
