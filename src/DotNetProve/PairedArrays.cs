sealed partial class Proof
{
    // Array.Sort(keys, items) applies one permutation to both arrays.
    // The inverse maps a sorted position to its original row. Unlike
    // SortedIndex, it makes no promise about the order within a tie.
    sealed record RowOrder(string Keys, string Items, string Origin, Val Length)
    {
        public Dictionary<string, (Val Position, Val Source, Val Key)> Reads { get; } = [];
    }
    sealed record Column(RowOrder Order, bool Key, bool Descending);
    readonly Dictionary<string, Column> _columns = [];

    readonly HashSet<string> _rowReads = [];
    readonly HashSet<string> _choiceReads = [];
    int _firstChoice = int.MaxValue;

    void ObserveRow(State st, SpanV array, Val index)
    {
        if (_columns.Count == 0 || _indices.Count != 0 || index.Width != 32 ||
            !_columns.TryGetValue(MemoryVersion(st.Mem, array.Mem), out var column)) return;
        var order = column.Order;
        Val position = column.Descending
            ? _s.Binary("bvsub", _s.Binary("bvsub", order.Length, OneIndex), index) : index;
        if (order.Reads.ContainsKey(position.Smt)) return;
        var source = _s.Name($"({order.Origin} {position.Smt})", 32);
        _s.NoteAccess(source.Smt);
        (_firstChoice == int.MaxValue ? _rowReads : _choiceReads).Add(source.Smt);
        Cond Valid(Val i) => _s.Compare("bvult", i, order.Length);
        SortFact(Valid(index), Valid(source));
        // A shared source position transports all the caller's bounds.
        // For a scan the priority partition doesn't require key order.
        if (_s.BoundWideProducts) return;
        _s.ArrayIndices.Add(source.Smt);
        var key = RowValue(order.Keys, source);
        foreach (var (other, row, value) in order.Reads.Values)
        {
            var both = _s.And(Valid(position), Valid(other));
            SortFact(_s.And(both, _s.Not(_s.Compare("=", position, other))), _s.Not(_s.Compare("=", source, row)));
            SortFact(_s.And(both, _s.Compare("bvult", position, other)), _s.Compare("bvsle", key, value));
            SortFact(_s.And(both, _s.Compare("bvult", other, position)), _s.Compare("bvsle", value, key));
        }
        order.Reads.Add(position.Smt, (position, source, key));
    }

    Val RowValue(string memory, Val index)
    {
        var offset = ScaledBytes(_s.Resize(index, 64, false), 4);
        var bytes = Enumerable.Range(0, 4).Reverse().Select(i =>
            $"({memory} {_s.Binary("bvadd", offset, Smt.Const((uint)i, 64)).Smt})");
        return _s.Name($"(concat {string.Join(" ", bytes)})", 32);
    }

    bool ReorderArray(Callee call, string[] types, State st, Frame f, int pc, out bool dies)
    {
        dies = false;
        const string Sort = "System.Array::Sort(!!0[],!!1[])Void`2";
        const string Reverse = "System.Array::Reverse(!!0[])Void`1";
        bool paired = call.Key == Sort && types is ["Int32", "Int32"];
        if (!paired && !(call.Key == Reverse && types is ["Int32"]) || call.HasThis) return false;
        if (UsesZeroCore() && !ZeroLoanMember(call, "System.Private.CoreLib")) return false;
        RequireFrameworkMember(call);
        if (_indices.Count != 0) throw new Unsupported("reordering arrays inside a predicate");
        var keys = st.Stack[paired ? ^2 : ^1];
        var items = st.Stack[^1];
        st.Stack.RemoveRange(st.Stack.Count - (paired ? 2 : 1), paired ? 2 : 1);
        NumericGuard(st, _s.Not(Smt.NullOf(keys)), "null array in " + Short(call.Key), f, pc, "System.ArgumentNullException");
        if (st.Path.K == false) return dies = true;
        SpanV Destination(Val value)
        {
            if (WholeArray(value) is not int id || _regions[id].ArrayOf != "UInt32" || _constantMem.ContainsKey(id))
                throw new Unsupported("expected a complete writable Int32 array");
            UseArray(st, id, f.Method, pc);
            var a = value.Span!;
            if (_frames.Count != 0 && a.Length.K != 0)
                CheckWrite(st, id, a.Start, ScaledBytes(a.Length, 4), f.Method, pc);
            return a;
        }
        var first = Destination(keys);
        var length = first.Length;
        string input = MemoryVersion(st.Mem, first.Mem);
        // Copy all four bytes of a row together, retaining byte order.
        const string pos = "((_ extract 33 2) a)";
        string Move(string memory, string row) =>
            _s.MemFn($"({memory} (concat (_ bv0 30) {row} ((_ extract 1 0) a)))");
        if (!paired)
        {
            string reversed = Move(input, $"(bvsub (bvsub {length.Smt} (_ bv1 32)) {pos})");
            st.Mem = st.Mem.SetItem(first.Mem, reversed);
            if (_columns.TryGetValue(input, out var col)) _columns.Add(reversed, col with { Descending = !col.Descending });
            return true;
        }

        if (f.NoAlloc) throw new Unsupported("allocation behavior of array sorting");
        var second = Destination(items);
        if (first.Mem == second.Mem || Smt.NullOf(items).K != false)
            throw new Unsupported("paired sorting needs separate arrays and non-null items");
        NumericGuard(st, _s.Compare("bvule", length, second.Length), "sort items shorter than keys", f, pc, "System.ArgumentException");
        if (st.Path.K == false) return dies = true;
        if (length.Smt != second.Length.Smt &&
            Answer(_s.And(st.Path, _s.Not(_s.Compare("=", length, second.Length))), limitMs: 500) != "unsat")
            throw new Unsupported("paired sorting needs equal lengths");
        if (length.K is 0 or 1 || _singletonTrial &&
            Answer(_s.And(st.Path, _s.Not(_s.Compare("=", length, OneIndex))), limitMs: 500) == "unsat") return true;
        RequireExactWitness("a paired sort");
        string name = $"rowOrigin{_columns.Count}";
        _s.Defs.Append($"(declare-fun {name} ((_ BitVec 32)) (_ BitVec 32))\n");
        _inferredOrderState.Add(name);
        var order = new RowOrder(input, MemoryVersion(st.Mem, second.Mem), name, length);
        void Install(SpanV array, string memory, bool key)
        {
            string sorted = Move(memory, $"({name} {pos})");
            _columns.Add(sorted, new(order, key, false));
            st.Mem = st.Mem.SetItem(array.Mem, sorted);
        }
        Install(first, input, true);
        Install(second, order.Items, false);
        return true;
    }
}
