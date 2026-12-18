using System.Diagnostics.Contracts;

// A slot can have several origins after a branch. The low ten bits contain
// lifetime flags and the remaining bits identify parameters and array sites.
[Flags]
enum Lifetime : ulong
{
    None = 0, Outer = 1, Row = 2, Expired = 4, Scope = 8, ScopeAddress = 16,
    Moved = 32, Shared = 64, Invalidated = 128, Loan = 256, Direct = 512, Origins = ~1023UL
}

[Pure]
static class OwnershipRules
{
    // Use raw words here so self-proofs cover all combinations of flags.
    const ulong Origins = (ulong)Lifetime.Origins, Outer = (ulong)Lifetime.Outer;
    const ulong Moved = (ulong)Lifetime.Moved, Shared = (ulong)Lifetime.Shared;
    const ulong Invalidated = (ulong)Lifetime.Invalidated, Loan = (ulong)Lifetime.Loan;
    const ulong Direct = (ulong)Lifetime.Direct;
    public const int MaxOrigins = 54;

#if SELF_PROOF
    [NoThrow, NoAlloc, NoOverflow, Deterministic]
#endif
    public static ulong OriginBit(int slot)
    {
        Contract.Requires(slot >= 0 && slot < MaxOrigins);
        Contract.Ensures((Contract.Result<ulong>() >> 10) == (1UL << slot));
        Contract.Ensures((Contract.Result<ulong>() & ~Origins) == 0);
        return 1UL << (10 + slot);
    }

#if SELF_PROOF
    [NoThrow, NoAlloc, Deterministic]
#endif
    public static bool CanTakeExclusive(ulong value, ulong loans, bool move)
    {
        // Reborrowing a mutable loan is legal. Moving it is not. At a
        // join every possible origin must grant the requested permission.
        Contract.Ensures(Contract.Result<bool>() == (value >= 1024 &&
            (value & (ulong)(Lifetime.Outer | Lifetime.Expired | Lifetime.Scope | Lifetime.ScopeAddress |
                             Lifetime.Moved | Lifetime.Shared | Lifetime.Invalidated)) == 0 &&
            ((value & Direct) != 0 || (value & Loan) != 0) &&
            (!move || ((value & Loan) == 0 && ((value & loans) >> 10) == 0))));
        if ((value & Origins) == 0 || (value & (Direct | Loan)) == 0 ||
            (value & ~(Origins | Direct | Loan | (ulong)Lifetime.Row)) != 0) return false;
        return !move || (value & (Loan | (loans & Origins))) == 0;
    }

    // A field handoff must not create a cycle or put arena storage in
    // an object that can survive disposal. The caller checks permissions.
#if SELF_PROOF
    [NoThrow, NoAlloc, Deterministic]
#endif
    public static bool CanAttach(ulong parent, ulong child, bool sameScope)
    {
        Contract.Ensures(Contract.Result<bool>() == (((child & (ulong)Lifetime.Row) == 0 ||
            (sameScope && (parent & (ulong)Lifetime.Row) != 0)) &&
            ((parent >> 10) & (child >> 10)) == 0));
        ulong forbidden = parent & Origins;
        if (!sameScope || (parent & (ulong)Lifetime.Row) == 0) forbidden |= (ulong)Lifetime.Row;
        return (child & forbidden) == 0;
    }

    // A use of the root, or a new exclusive projection, ends previous
    // mutable views. An unused view need not cause a failure.
#if SELF_PROOF
    [NoThrow, NoAlloc, Deterministic]
#endif
    public static ulong EndLoan(ulong alias, ulong roots)
    {
        Contract.Ensures((Contract.Result<ulong>() & ~Invalidated) == (alias & ~Invalidated));
        Contract.Ensures(((Contract.Result<ulong>() & Invalidated) != 0) ==
            ((alias & Invalidated) != 0 || ((alias & Loan) != 0 && ((alias & roots) >> 10) != 0)));
        return (alias & Loan) != 0 && (alias & roots & Origins) != 0 ? alias | Invalidated : alias;
    }

#if SELF_PROOF
    [NoThrow, NoAlloc, Deterministic]
#endif
    public static ulong AfterOwnerUse(ulong alias, ulong owner, bool move)
    {
        Contract.Ensures((Contract.Result<ulong>() & alias) == alias);
        Contract.Ensures((Contract.Result<ulong>() & ~(Moved | Invalidated)) ==
                         (alias & ~(Moved | Invalidated)));
        Contract.Ensures(((Contract.Result<ulong>() & Moved) != 0) ==
            ((alias & Moved) != 0 || (move && ((alias & owner) >> 10) != 0)));
        Contract.Ensures(((Contract.Result<ulong>() & Invalidated) != 0) ==
            ((alias & Invalidated) != 0 ||
             (!move && (alias & Shared) != 0 && ((alias & owner) >> 10) != 0)));

        if ((alias & owner & Origins) == 0) return alias;
        if (move) return alias | Moved;
        return (alias & Shared) != 0 ? alias | Invalidated : alias;
    }

#if SELF_PROOF
    [NoThrow, NoAlloc, Deterministic]
#endif
    public static bool WithinBorrowSources(ulong value, ulong declared)
    {
        Contract.Ensures(Contract.Result<bool>() == ((value & Outer) == 0 &&
            value >= 1024 && ((value & declared) >> 10) == (value >> 10)));
        var sources = value & Origins;
        return sources != 0 && (sources & ~declared) == 0 && (value & Outer) == 0;
    }

    // Bit 0 certifies independence on every incoming path. Bit 1
    // records whether any incoming path still owes a replacement.
#if SELF_PROOF
    [NoThrow, NoAlloc, Deterministic]
#endif
    public static int JoinFieldFacts(int left, int right)
    {
        Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= 3);
        Contract.Ensures(((Contract.Result<int>() & 1) != 0) == ((left & 1) != 0 && (right & 1) != 0));
        Contract.Ensures(((Contract.Result<int>() & 2) != 0) == ((left & 2) != 0 || (right & 2) != 0));
        return (left & right & 1) | ((left | right) & 2);
    }

#if SELF_PROOF
    [NoThrow, NoAlloc, Deterministic]
#endif
    public static bool SingleRoot(ulong value)
    {
        Contract.Ensures(Contract.Result<bool>() == (value >= 1024 &&
            ((value >> 10) & unchecked(0UL - (value >> 10))) == (value >> 10)));
        ulong roots = value & Origins;
        return roots != 0 && (roots & (roots - 1)) == 0;
    }

    // Empty slices never conflict. Widen before adding so even a range
    // that would fail a runtime bounds check cannot wrap its endpoint.
#if SELF_PROOF
    [NoThrow, NoAlloc, NoOverflow, Deterministic]
#endif
    public static bool DisjointRanges(int first, int count, int other, int size)
    {
        Contract.Requires(first >= 0 && count >= 0 && other >= 0 && size >= 0);
        Contract.Ensures(Contract.Result<bool>() == (count == 0 || size == 0 ||
            (first <= other ? other - first >= count : first - other >= size)));
        return count == 0 || size == 0 || (long)first + count <= other || (long)other + size <= first;
    }

    // Each path must return a known range with the declared permission.
    // A join may add range origins and arena provenance.
#if SELF_PROOF
    [NoThrow, NoAlloc, Deterministic]
#endif
    public static bool MatchesSpan(ulong value, ulong ranges, bool mutable)
    {
        Contract.Ensures(Contract.Result<bool>() == (value >= 1024 &&
            ((value & ranges) >> 10) == (value >> 10) &&
            (value & (ulong)(Lifetime.Outer | Lifetime.Expired | Lifetime.Scope |
                Lifetime.ScopeAddress | Lifetime.Moved | Lifetime.Invalidated | Lifetime.Direct)) == 0 &&
            ((value & Loan) != 0) == mutable && ((value & Shared) != 0) != mutable));
        ulong allowed = (ranges & Origins) | (ulong)Lifetime.Row;
        return (value & Origins) != 0 && (value & ~allowed) == (mutable ? Loan : Shared);
    }

    // A negative offset represents unknown provenance. Never turn an
    // unknown or overflowing sum into evidence of disjoint storage.
#if SELF_PROOF
    [NoThrow, NoAlloc, NoOverflow, Deterministic]
#endif
    public static int SliceStart(int parent, int offset)
    {
        Contract.Ensures(Contract.Result<int>() == (parent < 0 || offset < 0 ||
            (long)parent + offset > int.MaxValue ? -1L : (long)parent + offset));
        if (parent < 0 || offset < 0 || offset > int.MaxValue - parent) return -1;
        return parent + offset;
    }

    // Landing on the header starts the next iteration. The instruction
    // containing the back edge is still part of the current iteration.
#if SELF_PROOF
    [NoThrow, NoAlloc, NoOverflow, Deterministic]
#endif
    public static bool LeavesIteration(int header, int last, int target)
    {
        Contract.Ensures(Contract.Result<bool>() ==
            !((long)target - header > 0 && (long)last - target >= 0));
        return target <= header || target > last;
    }

    // Relocating storage ends both kinds of view, even for a zero-length
    // slice. Direct aliases retain ownership of the collection itself.
#if SELF_PROOF
    [NoThrow, NoAlloc, Deterministic]
#endif
    public static ulong AfterStorageChange(ulong alias, ulong affected)
    {
        Contract.Ensures((Contract.Result<ulong>() & ~Invalidated) == (alias & ~Invalidated));
        Contract.Ensures(((Contract.Result<ulong>() & Invalidated) != 0) ==
            ((alias & Invalidated) != 0 || ((alias & Loan) != 0 || (alias & Shared) != 0) &&
             ((alias >> 10) & (affected >> 10)) != 0));
        return (alias & (Loan | Shared)) != 0 && (alias & affected & Origins) != 0
            ? alias | Invalidated : alias;
    }

    // A read can expose a child shared by several slots or keys. Preserve
    // every possible source and its arena lifetime, never write permission.
#if SELF_PROOF
    [NoThrow, NoAlloc, Deterministic]
#endif
    public static ulong SharedProjection(ulong source)
    {
        Contract.Ensures((Contract.Result<ulong>() >> 10) == (source >> 10));
        Contract.Ensures((Contract.Result<ulong>() & (ulong)Lifetime.Row) == (source & (ulong)Lifetime.Row));
        Contract.Ensures((Contract.Result<ulong>() & ~(Origins | (ulong)Lifetime.Row)) == Shared);
        return (source & (Origins | (ulong)Lifetime.Row)) | Shared;
    }

    // Unlike possible origins, these guarantees must hold on every path.
    // A callee can establish the exact type, but its local allocation
    // context alone cannot prove that storage belongs to the caller's row.
#if SELF_PROOF
    [NoThrow, NoAlloc, Deterministic]
#endif
    public static int MeetTableFacts(int left, int right, bool returning)
    {
        Contract.Ensures((Contract.Result<int>() & ~7) == 0);
        Contract.Ensures(((Contract.Result<int>() & 1) != 0) == ((left & 1) != 0 && (right & 1) != 0));
        Contract.Ensures(((Contract.Result<int>() & 2) != 0) == ((left & 2) != 0 && (right & 2) != 0));
        Contract.Ensures(((Contract.Result<int>() & 4) != 0) == (!returning && (left & 4) != 0 && (right & 4) != 0));
        return left & right & (returning ? 3 : 7);
    }

    // A removal can split ownership only if the item's entire graph
    // is independent of the remaining collection. Keep the arena bit.
#if SELF_PROOF
    [NoThrow, NoAlloc, Deterministic]
#endif
    public static ulong RemovedElement(ulong container, ulong site, bool independent)
    {
        Contract.Ensures((Contract.Result<ulong>() >> 10) == (independent ? site >> 10 : container >> 10));
        Contract.Ensures((Contract.Result<ulong>() & (ulong)Lifetime.Row) == (container & (ulong)Lifetime.Row));
        Contract.Ensures((Contract.Result<ulong>() & ~(Origins | (ulong)Lifetime.Row)) ==
            (independent ? Direct : Shared));
        return (container & (ulong)Lifetime.Row) |
            (independent ? (site & Origins) | Direct : (container & Origins) | Shared);
    }
}
