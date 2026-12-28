sealed partial class Proof
{
    // An input prefix has a unique top sum, including ties. Name this
    // mathematical value by immutable source, prefix length and limit.
    readonly Dictionary<string, string> _largestSums = [];
    readonly HashSet<string> _priorityUpdates = [];

    Val LargestSum(State st, SpanV array, Val length, Val limit)
    {
        string memory = MemoryVersion(st.Mem, array.Mem);
        if (!_largestSums.TryGetValue(memory, out string? fn))
        {
            fn = $"largestSum{_largestSums.Count}";
            _s.Defs.Append($"(declare-fun {fn} ((_ BitVec 32) (_ BitVec 32)) (_ BitVec 64))\n");
            _largestSums.Add(memory, fn);
            _inferredOrderState.Add(fn);
        }
        var total = _s.Name($"({fn} {length.Smt} {limit.Smt})", 64);
        return _s.Ite(_s.And(_s.NonZero(length), _s.Compare("bvsgt", limit, ZeroIndex)), total, Smt.Const(0, 64));
    }

    const int ExactPriorityItems = 4;

    bool ShortPriorityInput(State st, SpanV array)
    {
        if (array.Length.K is { } n) return n <= ExactPriorityItems;
        // Predicate evaluation runs on the index range alone. Check the
        // caller's length bound without restricting that range.
        if (_indices.Count != 0 && !MadeBeforeForAll(array)) return false;
        var path = _indices.Count == 0 ? st.Path : _forAllOuterPath;
        var longer = _s.Compare("bvugt", array.Length, Smt.Const(ExactPriorityItems, 32));
        return Answer(_s.And(path, longer), limitMs: 100) == "unsat";
    }

    void LargestSumSpec(State st, Frame f, int pc)
    {
        var values = st.Stack[^3];
        var length = st.Stack[^2];
        var limit = st.Stack[^1];
        st.Stack.RemoveRange(st.Stack.Count - 3, 3);
        if (WholeArray(values) is not int region || _regions[region].ArrayOf != "UInt32")
            throw new Unsupported("SumLargest needs a complete Int32 array");
        UseArray(st, region, f.Method, pc);
        var array = values.Span!;
        var valid = _s.And(_s.Not(Smt.NullOf(values)), _s.Compare("bvule", length, array.Length));
        Oblige(st, valid, "SumLargest outside the array", f.Method, pc);
        st.Path = _s.And(st.Path, valid);
        // Independently sort short concrete inputs and counterexample
        // prefixes so the abstract function never supplies a witness.
        // On a singleton replay the original array has one element.
        // Keep the index symbolic for predicates, including empty prefixes.
        if (_singletonTrial && _inputArrays.Contains(region))
        {
            var take = _s.And(_s.NonZero(length), _s.Compare("bvsgt", limit, ZeroIndex));
            st.Stack.Add(_s.Ite(take, _s.Resize(ElementOf(st, array, ZeroIndex), 64, true), Smt.Const(0, 64)));
            return;
        }
        bool replay = _loopPrefixSites != null;
        if (replay && _indices.Count == 0)
            st.Path = _s.And(st.Path, _s.Compare("bvule", array.Length, Smt.Const(ExactPriorityItems, 32)));
        if (replay && _indices.Count == 0 ||
            !_largestSums.ContainsKey(MemoryVersion(st.Mem, array.Mem)) && ShortPriorityInput(st, array))
        {
            int n = array.Length.K is <= ExactPriorityItems ? (int)array.Length.K.Value : ExactPriorityItems;
            var sorted = new Val[n];
            Val total = Smt.Const(0, 64);
            for (int i = 0; i < n; i++)
            {
                var k = Smt.Const((uint)i, 32);
                var v = _s.Ite(_s.Compare("bvult", k, length), ElementOf(st, array, k), Smt.Const(0x80000000, 32));
                for (int j = 0; j < i; ++j)
                {
                    var earlier = _s.Compare("bvsgt", v, sorted[j]);
                    (sorted[j], v) = (_s.Ite(earlier, v, sorted[j]), _s.Ite(earlier, sorted[j], v));
                }
                sorted[i] = v;
            }
            for (int i = 0; i < n; ++i)
            {
                var k = Smt.Const((uint)i, 32);
                var take = _s.And(_s.Compare("bvult", k, length), _s.Compare("bvslt", k, limit));
                total = _s.Ite(take, _s.Binary("bvadd", total, _s.Resize(sorted[i], 64, true)), total);
            }
            st.Stack.Add(total);
            return;
        }
        if (replay) throw new Unsupported("a symbolic SumLargest inside a short predicate replay");
        RequireExactWitness("SumLargest");
        st.Stack.Add(LargestSum(st, array, length, limit));
    }

    void CheckRetainedTotal(LoopFacts facts, QueueEviction eviction, LoopLoad source, Val i,
        RetainedQueue? retained, QueueVersion queue)
    {
        var head = facts.Head;
        var total = head.Locals[eviction.Total];
        var zero = Smt.Const(0, 64);
        if (facts.Assuming)
        {
            var value = LargestSum(facts.Entry, source.Read(facts.Entry).Span!, i, eviction.Limit(facts.Entry));
            facts.Add(_s.Compare("=", total, value));
            // At most Int32.MaxValue entries, each a signed Int32.
            facts.Add(_s.Compare("bvsle", Smt.Const(0xc000000000000000UL, 64), total));
            facts.Add(_s.Compare("bvsle", total, Smt.Const(0x4000000000000000UL, 64)));
        }
        else if (facts.BeforeStep is { } before)
        {
            // Retention checks establish the top partition. Insert the
            // new value and subtract exactly the item actually evicted.
            var old = retained!.Prefix;
            var added = queue.Entries[0];
            var removed = queue.Prefix!.Removed ?? PrefixPosition;
            var refund = _s.Ite(added.Live, old.At(removed).Element, added.Element);
            var grew = _s.Compare("bvult", old.Count, queue.Count);
            var gross = _s.Binary("bvadd", before[eviction.Total], _s.Resize(added.Element, 64, true));
            var net = _s.Ite(grew, gross, _s.Binary("bvsub", gross, _s.Resize(refund, 64, true)));
            var update = _s.Compare("=", total, net);
            _priorityUpdates.Add(update.Smt);
            facts.Add(update);
        }
        else facts.Add(_s.Compare("=", total, zero));
        if (eviction.Record is { } record)
            CheckPrefixMaximum(facts, record, source.Read(facts.Entry).Span!, i, total, eviction.Limit(facts.Entry), queue.Count);
    }

    void CheckPrefixMaximum(LoopFacts facts, PriorityRecord record, SpanV array, Val i, Val total, Val limit, Val count)
    {
        var factors = record.Factors.Read(facts.Entry).Span ?? throw new Unsupported("a missing score array");
        var best = facts.Head.Locals[record.Best];
        var seed = facts.Entry.Locals[record.Best];
        var first = _s.Binary("bvsub", limit, OneIndex);
        Cond Eq(Val x, Val y) => _s.Compare("=", x, y);
        Cond Lt(Val x, Val y) => _s.Compare("bvult", x, y);
        Val Read(SpanV a, Val pos)
        {
            ObserveRow(facts.Entry, a, pos);
            return _s.Resize(ElementOf(facts.Entry, a, pos), 64, true);
        }
        (Val Value, Cond Fits) Score(Val sum, Val j)
        {
            var factor = Read(factors, j);
            var value = _s.Binary(record.Operation, sum, factor);
            int wide = OverflowMath.ArithmeticBits(64, record.Operation == "bvmul");
            var product = _s.Binary(record.Operation, _s.Resize(sum, wide, true), _s.Resize(factor, wide, true));
            return (value, Eq(_s.Resize(value, wide, true), product));
        }

        facts.Add(_s.Compare("bvsgt", limit, ZeroIndex));
        facts.Add(_s.Compare("bvule", array.Length, factors.Length));
        if (facts.Assuming)
        {
            // Some retained element is no larger than the mean, and some
            // is no smaller. Use the source positions to inherit bounds.
            var lo = _s.Fresh($"retainedLow{_loopValues.Count}", 32);
            var hi = _s.Fresh($"retainedHigh{_loopValues.Count}", 32);
            _s.NoteAccess(lo.Smt);
            _s.NoteAccess(hi.Smt);
            _s.BoundWideProducts = true;
            Val Bound(Val pos)
            {
                var x = _s.Resize(count, 64, false);
                var y = Read(array, pos);
                var product = _s.Binary("bvmul", x, y);
                // Both inputs fit Int32, so the widened product fits too.
                _s.TrackSignedProduct(x, y, product, Cond.True);
                return product;
            }
            var empty = _s.Not(_s.NonZero(count));
            facts.Add(_s.Or(empty, _s.And(Lt(lo, i), Lt(hi, i))));
            facts.Add(_s.Or(empty, _s.And(_s.Compare("bvsle", Bound(lo), total), _s.Compare("bvsle", total, Bound(hi)))));
            // For a sum times another input, three factors of at most
            // 20 bits leave room in Int64 for a change to the total.
            if (_columns.Count != 0)
            {
                Cond Small(Val x) => Lt(x, Smt.Const(1 << 20, x.Width));
                var small = _s.And(Small(count), _s.And(Small(Read(array, lo)), Small(Read(array, hi))));
                facts.Add(_s.Or(_s.Not(small), Lt(total, Smt.Const(1UL << 40, 64))));
            }
            facts.Add(_s.Or(_s.Not(Lt(i, limit)), Eq(best, seed)));

            // The first full prefix establishes an attained maximum. Each
            // later step either keeps it or chooses the new prefix score.
            (Val Value, Cond Fits) At(Val j) =>
                Score(LargestSum(facts.Entry, array, _s.Binary("bvadd", j, OneIndex), limit), j);
            var history = facts.All(first, i, j =>
            {
                var score = At(j);
                return _s.And(score.Fits, _s.Compare("bvsle", score.Value, best));
            });
            _scoreHistory.Add(history.Smt);
            facts.Add(history);
            var witness = _s.Fresh($"bestAt{_loopValues.Count}", 32);
            _s.NoteAccess(witness.Smt);
            if (_columns.TryGetValue(MemoryVersion(facts.Entry.Mem, array.Mem), out var values) &&
                _columns.TryGetValue(MemoryVersion(facts.Entry.Mem, factors.Mem), out var keys) &&
                values is { Key: false, Descending: true } && keys is { Key: true, Descending: true } &&
                ReferenceEquals(values.Order, keys.Order))
                _prefixChoice = new(values.Order, array, factors, facts.Entry.Fork(facts.Entry.Pc, facts.Entry.Path), witness);
            var inRange = _s.And(_s.Not(Lt(witness, first)), Lt(witness, i));
            facts.Add(_s.Or(Lt(i, limit), _s.And(inRange, Eq(best, At(witness).Value))));
        }
        else if (facts.BeforeStep is { } before)
        {
            var last = _s.Binary("bvsub", i, OneIndex);
            var current = Score(total, last);
            var prior = before[record.Best];
            facts.Add(_s.Or(Lt(i, limit), current.Fits));
            var take = _s.Or(Eq(i, limit), _s.Compare("bvslt", prior, current.Value));
            var next = _s.Ite(Lt(i, limit), seed, _s.Ite(take, current.Value, prior));
            facts.Add(Eq(best, next));
        }
    }
}
