sealed record IteratorSource(string Item, Val First, Val Last, Val Step, ListV? Items = null)
{
    // For a list: its region and the memory it had at the start.
    public int Collection { get; init; } = -1;
    public string? Version { get; init; }
    public int Array { get; init; } = -1;
    public Func<State, Val, Val>? Current { get; init; }
    // Held by one foreach. No other code can move it.
    public bool Private { get; init; }
}

sealed partial class Proof
{
    const string EnumerableType = "System.Collections.Generic.IEnumerable`1";
    const string IteratorType = "System.Collections.Generic.IEnumerator`1";
    const string GetIterator = EnumerableType + "::GetEnumerator()" + IteratorType + "<!0>";
    const string IteratorMove = "System.Collections.IEnumerator::MoveNext()Boolean";
    const string IteratorCurrent = IteratorType + "::get_Current()!0";

    static bool ImmutableEnumerates(string key) => key.StartsWith(ImmutablePrefix, StringComparison.Ordinal);

    IteratorSource? KnownIterator(Val v) =>
        v.Ref is { Offset.K: 0 } at ? _regions[at.Mem].Iterator : null;

    // The source is immutable. Each GetEnumerator allocates a private
    // position shared by all aliases to this particular enumerator.
    bool IteratorCall(Callee call, State st, Frame f, int pc)
    {
        if (!IterationCall(call.Key)) return false;
        var receiver = HeldValue(st, st.Stack[^1]);
        if (call.Key == GetIterator || DirectItems(call.Key))
        {
            if (call.TypeArgs is not [var argument]) return false;
            var item = Subst(argument, f.TypeArgs);
            IteratorSource input;
            if (item == "Int32" && receiver.Sequence is { Text: null } range)
                input = new(item, range.First, range.Last, range.Step);
            else if (receiver.List is { Keep: null, Raw: null } list)
            {
                // The list is indexed lazily. An arbitrary IEnumerable
                // could run user code in any of its iterator operations.
                CheckElementName(item);
                if (!PrimitiveRules.Integral(Primitive(item)) &&
                    !(TrySlotOf(item) is { Kind: 's' } slot && IsStruct(slot) && PlainStruct(item)))
                    return false;
                input = new(item, ZeroIndex, _s.Binary("bvsub", list.Length, OneIndex), OneIndex, list);
            }
            else
            {
                if (receiver.IsNullLiteral && !ImmutableEnumerates(call.Key) || receiver.Ref == null && receiver.Span == null && receiver.Items == null && receiver.Strings == null && receiver.List?.Raw == null &&
                    !ImmutableEnumerates(call.Key)) return false;
                if (!ImmutableEnumerates(call.Key)) RequireFrameworkMember(call);
                NumericGuard(st, _s.Not(Smt.NullOf(receiver)), "enumerates a null sequence", f, pc, "System.NullReferenceException");
                if (st.Path.K == false)
                {
                    PopNumber(st);
                    return true;
                }
                if (ItemsOf(st, receiver, item, f, pc, direct: DirectItems(call.Key)) is not { } known) return false;
                input = known with { Private = f.ItemLoops.Any(l => l.Begin > pc && l.Begin <= pc + 12) };
                _iterates = true;
            }
            if (!ImmutableEnumerates(call.Key)) RequireFrameworkMember(call);
            PopNumber(st);
            NumericGuard(st, _s.Not(Smt.NullOf(receiver)), "enumerates a null sequence", f, pc, "System.NullReferenceException");
            if (st.Path.K == false) return true;
            if (call.Key == GetIterator && Allocates(st, "creates a sequence enumerator", f, pc))
            {
                st.Path = Cond.False;
                return true;
            }
            int id = _regions.Count;
            _regions.Add(new("sequence enumerator", Smt.Const(IteratorBytes, 64), IsObject: true, Logical: true, Exact: true)
                { Iterator = input });
            st.Mem = st.Mem.SetItem(id, ZeroMem());
            st.Stack.Add(new("object", 0, null, Ref: new(id, Smt.Const(0, 64))));
            return true;
        }
        if (KnownIterator(receiver) is not { } source ||
            CurrentItem(call.Key) && (call.TypeArgs is not [var element] || Subst(element, f.TypeArgs) != source.Item)) return false;
        if (!ImmutableEnumerates(call.Key)) RequireFrameworkMember(call);
        PopNumber(st);
        NumericGuard(st, _s.Not(Smt.NullOf(receiver)), "calls a null sequence enumerator", f, pc, "System.NullReferenceException");
        if (st.Path.K == false) return true;
        var status = receiver.Ref!;
        var position = new RefV(status.Mem, Smt.Const(4, 64));
        UseArray(st, status.Mem, f.Method, pc);
        // Keep disposal separate so an ordinary move never has to
        // query the solver about a symbolic position or completion flag.
        var disposed = new RefV(status.Mem, Smt.Const(8, 64));
        if (call.Key == DisposeObject)
        {
            Store(st, disposed, OneIndex, 4, f, pc);
            return true;
        }
        bool reads = CurrentItem(call.Key);
        if (!reads && source.Collection >= 0)
        {
            NumericGuard(st, _s.Not(_s.NonZero(LoadMem(st.Mem, IteratorField(status, IteratorStale), 4))),
                "changes a list while a foreach is reading it", f, pc, "System.InvalidOperationException");
            if (st.Path.K == false) return true;
        }
        var closed = LoadMem(st.Mem, disposed, 4);
        if (closed.K != 0 && Feasible(_s.And(st.Path, _s.NonZero(closed))))
            throw new Unsupported("using a disposed sequence enumerator");
        // 0 before the first move, 1 on an element, 2 exhausted.
        var phase = LoadMem(st.Mem, status, 4);
        var current = LoadMem(st.Mem, position, 4);
        if (reads)
        {
            NumericGuard(st, _s.Compare("=", phase, OneIndex), "reads Current outside enumeration",
                f, pc, "System.InvalidOperationException");
            if (st.Path.K != false) st.Stack.Add(source.Items?.At(current) ?? source.Current?.Invoke(st, current) ?? current);
            return true;
        }

        // Compare the mathematical next value with the inclusive bound
        // before narrowing it. Even Int32.MinValue is a valid step.
        Val Wide(Val x) => _s.Resize(x, 64, true);
        var candidate = _s.Ite(_s.NonZero(phase),
            _s.Binary("bvadd", Wide(current), Wide(source.Step)), Wide(source.First));
        var down = _s.Compare("bvslt", source.Step, ZeroIndex);
        var limit = Wide(source.Last);
        var within = _s.Or(_s.And(down, _s.Compare("bvsge", candidate, limit)),
            _s.And(_s.Not(down), _s.Compare("bvsle", candidate, limit)));
        var moved = _s.And(_s.Compare("bvult", phase, Smt.Const(2, 32)), within);
        Store(st, position, _s.Resize(candidate, 32, true), 4, f, pc);
        Store(st, status, _s.Ite(moved, OneIndex, Smt.Const(2, 32)), 4, f, pc);
        st.Stack.Add(_s.FromCond(moved));
        return true;
    }
}
