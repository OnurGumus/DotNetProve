sealed partial class Proof
{
    // A snapshot is identified by its bytes and length, not its address.
    // Clone shares the immutable byte function until either array changes.
    // Equal keys receive distinct ranks in input order. Sorting Int32s
    // exposes just the values, so no stability of Array.Sort is required.
    sealed class SortedArray(string memory, string rank, Val length)
    {
        public string Memory => memory;
        public string Rank => rank;
        public Val Length => length;
        public Val[]? Positions;
        public readonly List<(Val Index, Val Value, Val Position)> Items = [];
        public readonly Dictionary<string, (Val Position, Val Value)> Reads = [];
    }

    readonly Dictionary<(string Memory, string Length), SortedArray> _sortedSnapshots = [];
    readonly Dictionary<string, SortedArray> _sortedVersions = [];
    readonly HashSet<int> _arrayClones = [];

    void SortFact(Cond guard, Cond property)
    {
        if (guard.K == false || property.K == true) return;
        _s.Defs.Append($"(assert (=> {guard.Smt} {property.Smt}))\n");
    }

    Val SortedRead(SortedArray order, Val position)
    {
        if (order.Reads.TryGetValue(position.Smt, out var known)) return known.Value;
        var offset = ScaledBytes(_s.Resize(position, 64, false), 4);
        var bytes = Enumerable.Range(0, 4).Reverse().Select(i =>
            $"({order.Memory} {_s.Binary("bvadd", offset, Smt.Const((uint)i, 64)).Smt})");
        var value = _s.Name($"(concat {string.Join(" ", bytes)})", 32);
        var valid = _s.Compare("bvult", position, order.Length);
        foreach (var (other, item) in order.Reads.Values)
        {
            if (order.Items.Count != 0 && !order.Items.Any(x => x.Position == other)) continue;
            var both = _s.And(valid, _s.Compare("bvult", other, order.Length));
            SortFact(_s.And(both, _s.Compare("bvult", position, other)), _s.Compare("bvsle", value, item));
            SortFact(_s.And(both, _s.Compare("bvult", other, position)), _s.Compare("bvsle", item, value));
        }
        order.Reads.Add(position.Smt, (position, value));
        return value;
    }

    Val SortedIndex(State st, SpanV source, SortedArray order, Val index)
    {
        if (order.Positions is { } positions)
        {
            Val result = ZeroIndex;
            for (int i = 0; i < positions.Length; ++i)
                result = _s.Ite(_s.Compare("=", index, Smt.Const((uint)i, 32)), positions[i], result);
            return result;
        }
        foreach (var item in order.Items)
            if (item.Index.Smt == index.Smt) return item.Position;
        var value = ElementOf(st, source, index);
        var position = _s.Name($"({order.Rank} {index.Smt})", 32) with { View = IntegerView.Signed };
        var valid = _s.Compare("bvult", index, order.Length);
        SortFact(valid, _s.Compare("bvult", position, order.Length));
        SortFact(valid, _s.Compare("=", SortedRead(order, position), value));
        // Lexicographic order on (value, original index) is strict even
        // for duplicates. Each valid occurrence gets exactly one slot.
        foreach (var (j, y, rank) in order.Items)
        {
            var both = _s.And(valid, _s.Compare("bvult", j, order.Length));
            var before = _s.Or(_s.Compare("bvslt", value, y),
                _s.And(_s.Compare("=", value, y), _s.Compare("bvult", index, j)));
            SortFact(both, _s.Compare("=", _s.FromCond(before), _s.FromCond(_s.Compare("bvult", position, rank))));
            SortFact(_s.And(both, _s.Not(_s.Compare("=", index, j))), _s.Not(_s.Compare("=", position, rank)));
        }
        order.Items.Add((index, value, position));
        return position;
    }

    // For short fixed lengths, compare every occurrence and put it at
    // its exact rank. Use the same byte layout as an ordinary array store.
    SortedArray SmallSort(State st, SpanV source, int n)
    {
        var values = Enumerable.Range(0, n).Select(i => ElementOf(st, source, Smt.Const((uint)i, 32))).ToArray();
        var positions = new Val[n];
        var mem = st.Mem;
        for (int i = 0; i < n; ++i)
        {
            Val rank = ZeroIndex;
            for (int j = 0; j < n; ++j)
            {
                if (i == j) continue;
                var before = _s.Compare(j < i ? "bvsle" : "bvslt", values[j], values[i]);
                rank = _s.Binary("bvadd", rank, _s.FromCond(before));
            }
            positions[i] = rank;
            mem = StoreMem(mem, source.Mem, ScaledBytes(_s.Resize(rank, 64, false), 4), values[i], 4);
        }
        return new(MemoryVersion(mem, source.Mem), "", source.Length) { Positions = positions };
    }

    SortedArray SortedSnapshot(State st, SpanV source)
    {
        var key = (MemoryVersion(st.Mem, source.Mem), source.Length.Smt);
        if (_sortedSnapshots.TryGetValue(key, out var known)) return known;
        if (source.Length.K is <= 8)
            return _sortedSnapshots[key] = SmallSort(st, source, (int)source.Length.K.Value);
        int id = _sortedSnapshots.Count;
        string memory = _s.FreshMem($"sorted_bytes_{id}"), rank = $"sorted_rank_{id}";
        _s.Defs.Append($"(declare-fun {rank} ((_ BitVec 32)) (_ BitVec 32))\n");
        var order = new SortedArray(memory, rank, source.Length);
        _sortedSnapshots.Add(key, order);
        // For small arrays instantiate the whole bijection. Otherwise
        // only observed ranks and reads participate. This suffices for a
        // proof but a model may omit occurrences, so guard refutations.
        if (_shortInputs && _inputArrays.Contains(source.Mem))
        {
            for (int i = 0; i < 3; ++i) SortedIndex(st, source, order, Smt.Const((uint)i, 32));
        }
        else
        {
            RequireExactWitness("sorted arrays");
            _inferredOrderState.Add(memory);
            _inferredOrderState.Add(rank);
        }
        return order;
    }

    bool SortedArrayMember(Callee call, string[] types, State st, Frame f, int pc, out bool dies)
    {
        dies = false;
        const string Index = "Prove::SortedIndex(Int32[],Int32)Int32";
        const string Clone = "System.Array::Clone()Object";
        const string Sort = "System.Array::Sort(!!0[])Void`1";
        const string Copy = ArrayModule + "Sort(!!0[])!!0[]`1";
        if (call.Key is not (Index or Clone or Sort or Copy)) return false;
        if (UsesZeroCore() && call.Key != Index && !ZeroLoanMember(call, "System.Private.CoreLib")) return false;
        if (call.HasThis != (call.Key == Clone) || (call.Key is Sort or Copy ? types is not ["Int32"] : types.Length != 0))
            return false;
        if (call.Key is Clone or Sort) RequireFrameworkMember(call);
        if (call.Key == Copy && !FSharpMember(call)) return false;
        if (_indices.Count != 0) throw new Unsupported("sorting or ranking inside a quantified predicate");
        var stack = st.Stack;
        bool observe = call.Key == Index;
        var input = stack[observe ? ^2 : ^1];
        var index = stack[^1];
        stack.RemoveRange(stack.Count - (observe ? 2 : 1), observe ? 2 : 1);
        NumericGuard(st, _s.Not(Smt.NullOf(input)), "null array in " + Short(call.Key), f, pc,
            call.Key == Clone ? "System.NullReferenceException" : "System.ArgumentNullException");
        if (st.Path.K == false) return dies = true;
        if (WholeArray(input) is not int region || _regions[region].ArrayOf != "UInt32")
            throw new Unsupported("expected a complete Int32 array");
        var source = input.Span!;
        UseArray(st, region, f.Method, pc);
        if (observe)
        {
            var valid = _s.Compare("bvult", index, source.Length);
            Oblige(st, valid, "SortedIndex outside the array", f.Method, pc);
            st.Path = _s.And(st.Path, valid);
            stack.Add(SortedIndex(st, source, SortedSnapshot(st, source), index));
            return true;
        }
        if (call.Key == Clone)
        {
            if (Allocates(st, "clones an array", f, pc)) return dies = true;
            var copy = NewArray(st, "Int32", source.Length, f.Method, pc);
            int dest = copy.Span!.Mem;
            _arrayClones.Add(dest);
            st.Mem = st.Mem.SetItem(dest, MemoryVersion(st.Mem, region));
            stack.Add(copy);
            return true;
        }

        if (f.NoAlloc) throw new Unsupported("allocation behavior of array sorting");
        var order = SortedSnapshot(st, source);
        if (call.Key == Copy)
        {
            var result = NewArray(st, "Int32", source.Length, f.Method, pc, shareEmpty: true);
            region = result.Span!.Mem;
            st.Mem = st.Mem.SetItem(region, order.Memory);
            stack.Add(result);
        }
        else
        {
            // The destination covers the entire region. Check any write
            // frame before installing the new version for all aliases.
            if (_constantMem.ContainsKey(region)) throw new Unsupported("sorting read-only memory");
            if (_frames.Count != 0 && source.Length.K != 0)
                CheckWrite(st, region, source.Start, ScaledBytes(source.Length, 4), f.Method, pc);
            st.Mem = st.Mem.SetItem(region, order.Memory);
        }
        if (order.Positions == null) _sortedVersions[order.Memory] = order;
        return true;
    }
}
