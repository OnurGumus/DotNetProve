using System.Collections.Immutable;

// Bytes is this array's size. Total also includes the distinct older
// arrays known to have survived until this allocation. UpperBound
// conservatively marks any total that may include unknown padding.
sealed record ArrayAllocation(Val Bytes, Val Total, ImmutableDictionary<int, Cond> Older, bool UpperBound, bool RowBound = false);
sealed record ArrayUse(int Region, MethodRef Method, int Pc, Cond Path);

sealed partial class Proof
{
    // Record the physical storage of fresh arrays in this invocation. After
    // each allocation, an older array used again on this path must have
    // survived that allocation. A stale local alone tells us nothing.
    void StartArray(State st, int region, Val length, int stride, bool upperBound = false)
    {
        if (!StorageLayout.TrackAllocation(nativeWidth, length.K == 0)) return;
        Val bytes = ScaledBytes(length, stride);
        if (ArrayHeader != 0)
        {
            // F# and ToArray may share empty arrays. Charge no storage for
            // an empty result, even when the length is symbolic.
            bytes = _s.Ite(_s.NonZero(length),
                _s.Binary("bvadd", bytes, Smt.Const(ArrayHeader, 64)), Smt.Const(0, 64));
        }
        st.FreshArrays = st.FreshArrays.Add(region, new(bytes, bytes, ImmutableDictionary<int, Cond>.Empty, upperBound));
    }

    void UseSpan(State st, SpanV span, MethodRef method, int pc, Cond? when = null)
    {
        if (!StorageLayout.TrackUse(st.FreshArrays.Count, when?.K == false, st.FreshArrays.ContainsKey(span.Mem))) return;
        UseArray(st, span.Mem, method, pc, _s.And(when ?? Cond.True, _s.NonZero(span.Length)));
    }

    void UseArray(State st, int region, MethodRef method, int pc, Cond? when = null)
    {
        if (st.FreshArrays.Count < 2 || when?.K == false || !st.FreshArrays.TryGetValue(region, out var used))
            return;
        when ??= Cond.True;
        if (st.LoopReads is { } reads)
        {
            // Pure loop bodies run on forks. Their reads belong to the
            // continuation once the loop's reachability guard is known.
            if (st.FreshArrays.Any(p => StorageLayout.LaterAllocation(p.Key, region, p.Value.Older.GetValueOrDefault(region)?.K == true)))
                reads.Add(new(region, method, pc, _s.And(st.Path, when)));
            return;
        }
        // Region numbers increase in allocation order. A later use covers
        // every intervening allocation, even if the most recent one is tiny.
        foreach (var (id, at) in st.FreshArrays)
        {
            if (id <= region) continue;
            // TryCopyTo may only access the array on some paths. A later
            // read charges it on the remaining paths, never a second time.
            Cond seen = at.Older.GetValueOrDefault(region, Cond.False);
            if (seen.K == true || seen == when) continue;
            Cond first = _s.And(when, _s.Not(seen));
            // Each array fits in 32 bits and there are at most Int32.MaxValue regions.
            Val total = _s.Binary("bvadd", at.Total, _s.Ite(first, used.Bytes, Smt.Const(0, 64)));
            // An overestimate cannot demonstrate exhaustion. An earlier
            // access may already have included a bounded allocation.
            bool bounded = used.UpperBound || at.UpperBound;
            if (bounded &&
                (total.K is not ulong bound || bound > NativeLimit))
                throw new Unsupported("the combined physical size of live struct arrays");
            // A group of eager copies is charged at the size of an arbitrary
            // row times the count. It is enough to prove that even the
            // largest such total fits. A larger estimate cannot refute.
            bool rows = used.RowBound || at.RowBound;
            if (rows && CopyMayFail(_s.And(st.Path, _s.And(first,
                _s.Compare("bvugt", total, Smt.Const(NativeLimit, 64))))))
                throw new Unsupported("cannot bound live storage including copied rows");
            var older = at.Older.SetItem(region, _s.Or(seen, when));
            st.FreshArrays = st.FreshArrays.SetItem(id, at with { Total = total, Older = older, UpperBound = bounded, RowBound = rows });
            Oblige(st, _s.Or(_s.Not(first), _s.Compare("bvule", total, Smt.Const(NativeLimit, 64))),
                "keeps arrays live beyond the target address space", method, pc);
        }
    }

    // A long reduction summarizes many iterations with one step (two for
    // a sum). Record which arrays its body can touch. Each distinct array
    // then gets its own arbitrary step, sharing the outer state and inputs.
    // A single step cannot see both sides of an iteration-dependent branch.
    T CollectReads<T>(State st, Func<T> run, out List<ArrayUse>? reads)
    {
        var outer = st.LoopReads;
        st.LoopReads = reads = st.FreshArrays.Count >= 2 ? [] : null;
        try { return run(); }
        finally { st.LoopReads = outer; }
    }

    void UseReductionArrays(State st, List<ArrayUse>? reads, Func<int, Val> step)
    {
        if (reads is null) return;
        foreach (int region in reads.Select(r => r.Region).Distinct())
        {
            CollectReads(st, () => step(region), out var iteration);
            foreach (var read in iteration ?? throw new Unsupported("missing loop array reads"))
                if (read.Region == region)
                    UseArray(st, region, read.Method, read.Pc, read.Path);
        }
    }

    // Keep allocations shared by both paths. Carry the path conditions of
    // the reads so mutually exclusive uses never count together.
    void MergeArrayUses(State result, State other)
    {
        foreach (var (id, at) in result.FreshArrays)
        {
            if (!other.FreshArrays.TryGetValue(id, out var right))
            {
                result.FreshArrays = result.FreshArrays.Remove(id);
                continue;
            }
            if (at.Older == right.Older && at.UpperBound == right.UpperBound) continue;
            var retained = ImmutableDictionary<int, Cond>.Empty;
            Val total = at.Bytes;
            foreach (int older in at.Older.Keys.Union(right.Older.Keys))
            {
                if (!result.FreshArrays.TryGetValue(older, out var array) || !other.FreshArrays.ContainsKey(older))
                    continue;
                Cond seen = _s.Or(_s.And(result.Path, at.Older.GetValueOrDefault(older, Cond.False)),
                    _s.And(other.Path, right.Older.GetValueOrDefault(older, Cond.False)));
                retained = retained.Add(older, seen);
                total = _s.Binary("bvadd", total, _s.Ite(seen, array.Bytes, Smt.Const(0, 64)));
            }
            result.FreshArrays = result.FreshArrays.SetItem(id, at with { Total = total, Older = retained, UpperBound = at.UpperBound || right.UpperBound });
        }
    }

    // An input list may be full. On .NET, growing a full list temporarily
    // retains the old buffer while allocating twice its capacity, capped at
    // Array.MaxLength. This is a possible failure: do not narrow the path
    // for callers whose list actually had spare capacity.
    void CheckInputGrowth(State st, Val count, int stride, MethodRef method, int pc)
    {
        ulong limit = StorageLayout.InputGrowthLimit(nativeWidth, nativeWidth == 32 && UsesZeroCore(), stride, MaxArrayLength);
        if (limit == MaxArrayLength) return;
        Oblige(st, _s.Compare("bvule", count, Smt.Const(limit, 32)),
            "may need list growth buffers larger than the target address space", method, pc);
    }
}
