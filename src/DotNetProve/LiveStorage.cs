using System.Collections.Immutable;

// Bytes is this array's size. Total also includes the distinct older
// arrays known to have survived until this allocation.
sealed record ArrayAllocation(Val Bytes, Val Total, ImmutableHashSet<int> Older);

sealed partial class Proof
{
    // Record the physical storage of fresh arrays in this invocation. After
    // each allocation, an older array used again on this path must have
    // survived that allocation. A stale local alone tells us nothing.
    void StartArray(State st, int region, Val length, int stride)
    {
        if (nativeWidth == 64 || length.K == 0) return;
        Val bytes = ScaledBytes(length, stride);
        if (ArrayHeader != 0)
        {
            // F# and ToArray may share empty arrays. Charge no storage for
            // an empty result, even when the length is symbolic.
            bytes = _s.Ite(_s.NonZero(length),
                _s.Binary("bvadd", bytes, Smt.Const(ArrayHeader, 64)), Smt.Const(0, 64));
        }
        st.FreshArrays = st.FreshArrays.Add(region, new(bytes, bytes, ImmutableHashSet<int>.Empty));
    }

    void UseArray(State st, int region, MethodRef method, int pc)
    {
        if (st.FreshArrays.Count < 2 || !st.FreshArrays.TryGetValue(region, out var used))
            return;
        // Region numbers increase in allocation order. A later use covers
        // every intervening allocation, even if the most recent one is tiny.
        foreach (var (id, at) in st.FreshArrays)
        {
            if (id <= region || at.Older.Contains(region)) continue;
            // Each array fits in 32 bits and there are at most Int32.MaxValue regions.
            Val total = _s.Binary("bvadd", at.Total, used.Bytes);
            st.FreshArrays = st.FreshArrays.SetItem(id, at with { Total = total, Older = at.Older.Add(region) });
            Oblige(st, _s.Compare("bvule", total, Smt.Const(NativeLimit, 64)),
                "keeps arrays live beyond the target address space", method, pc);
        }
    }

    // Only storage known to coexist on both paths can be counted after a
    // join. Never combine evidence from mutually exclusive branches.
    void MergeArrayUses(State result, State other)
    {
        foreach (var (id, at) in result.FreshArrays)
        {
            if (!other.FreshArrays.TryGetValue(id, out var right))
            {
                result.FreshArrays = result.FreshArrays.Remove(id);
                continue;
            }
            if (at.Older == right.Older) continue;
            var common = at.Older.Intersect(right.Older);
            Val total = at.Bytes;
            foreach (int older in common)
                total = _s.Binary("bvadd", total, result.FreshArrays[older].Bytes);
            result.FreshArrays = result.FreshArrays.SetItem(id, at with { Total = total, Older = common });
        }
    }

    // An input list may be full. On .NET, growing a full list temporarily
    // retains the old buffer while allocating twice its capacity, capped at
    // Array.MaxLength. This is a possible failure: do not narrow the path
    // for callers whose list actually had spare capacity.
    void CheckInputGrowth(State st, Val count, int stride, MethodRef method, int pc)
    {
        if (nativeWidth != 32 || UsesZeroCore()) return;
        ulong room = (uint.MaxValue - 2 * ArrayHeader) / (ulong)stride;
        // n + min(2n, MaxLength) fits iff 3n or n + MaxLength fits.
        // The initial capacity of four for n = 0 always fits.
        ulong limit = Math.Max(room / 3, room >= MaxArrayLength ? room - MaxArrayLength : 0);
        if (limit >= MaxArrayLength) return;
        Oblige(st, _s.Compare("bvule", count, Smt.Const(limit, 32)),
            "may need list growth buffers larger than the target address space", method, pc);
    }
}
