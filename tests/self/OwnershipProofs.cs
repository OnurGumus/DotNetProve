#if SELF_PROOF
static partial class CallerProofs
{
    const ulong Roots = (ulong)Lifetime.Origins;
    const ulong Row = (ulong)Lifetime.Row;
    const ulong Shared = (ulong)Lifetime.Shared;
    const ulong Direct = (ulong)Lifetime.Direct;
    const ulong Loan = (ulong)Lifetime.Loan;
    const ulong Invalidated = (ulong)Lifetime.Invalidated;

    // The ownership contract looks up a parameter by bit. Combining
    // different parameters must never recover an exact owner.
    [Prove]
    public static bool OriginSlots(int slot, int other)
    {
        Prove.Assume(slot >= 0 && slot < OwnershipRules.MaxOrigins);
        Prove.Assume(other >= 0 && other < OwnershipRules.MaxOrigins);
        ulong bit = OwnershipRules.OriginBit(slot);
        ulong second = OwnershipRules.OriginBit(other);
        if (bit != (1024UL << slot) || (bit & ~Roots) != 0) return false;
        return OwnershipRules.SingleRoot(bit | second) == (slot == other);
    }

    // A ref slot can transfer its contents. Other outstanding loans
    // block moves, but allow a mutable reborrow.
    [Prove]
    public static bool ExclusiveTransfer(ulong value, ulong mutable, ulong referenceSlots, bool move)
    {
        bool allowed = OwnershipRules.CanTakeExclusive(value, mutable & ~referenceSlots, move);
        ulong sources = value & Roots;
        ulong permission = value & ~(Roots | Row);
        if (sources == 0 || (permission != Direct && permission != Loan && permission != (Direct | Loan)))
            return !allowed;
        if (!move) return allowed;
        bool outstanding = (sources & mutable & ~referenceSlots) != 0;
        return allowed == (permission == Direct && !outstanding);
    }

    [Prove]
    public static bool AttachField(ulong parent, ulong child, bool sameScope)
    {
        bool allowed = OwnershipRules.CanAttach(parent, child, sameScope);
        if ((parent & child & Roots) != 0) return !allowed;
        if ((child & Row) == 0) return allowed;
        return allowed == (sameScope && (parent & Row) != 0);
    }

    // Ending mutable views and then using the owner invalidates exactly
    // the views that a storage relocation would invalidate.
    [Prove]
    public static bool EndViews(ulong alias, ulong owner)
    {
        bool overlaps = (alias & owner & Roots) != 0;
        ulong ended = OwnershipRules.EndLoan(alias, owner);
        ulong used = OwnershipRules.AfterOwnerUse(ended, owner, false);
        ulong relocated = OwnershipRules.AfterStorageChange(alias, owner);
        if (ended != (overlaps && (alias & Loan) != 0 ? alias | Invalidated : alias)) return false;
        if (used != relocated) return false;
        if (relocated != (overlaps && (alias & (Shared | Loan)) != 0 ? alias | Invalidated : alias)) return false;
        return OwnershipRules.AfterOwnerUse(alias, owner, true) ==
            (overlaps ? alias | (ulong)Lifetime.Moved : alias);
    }

    // Every matched span has a nonempty set of declared sources and just
    // the requested permission. An arena row can be present on either path.
    [Prove]
    public static bool SpanSources(ulong value, ulong declared, bool mutable)
    {
        bool matched = OwnershipRules.MatchesSpan(value, declared, mutable);
        bool allowed = OwnershipRules.WithinBorrowSources(value, declared);
        ulong sources = value & Roots;
        if (sources == 0 || (sources & ~declared) != 0 || (value & (ulong)Lifetime.Outer) != 0)
            return !allowed && !matched;
        return allowed && matched == ((value & ~(Roots | Row)) == (mutable ? Loan : Shared));
    }

    // An item still shared with its container grants the same access as a
    // projection. Only an independent item can start a new direct owner.
    [Prove]
    public static bool RemovedOwnership(ulong container, ulong site, bool independent)
    {
        ulong projected = OwnershipRules.SharedProjection(container);
        ulong result = OwnershipRules.RemovedElement(container, site, independent);
        if (projected != ((container & (Roots | Row)) | Shared)) return false;
        if (!independent) return result == projected;
        return result == ((site & Roots) | (container & Row) | Direct);
    }

    // Losing independence on one path is sufficient. A missing field
    // stays missing until every incoming path has replaced it.
    [Prove]
    public static bool FieldJoin(int left, int right)
    {
        int joined = OwnershipRules.JoinFieldFacts(left, right);
        bool independent = (left & 1) != 0 && (right & 1) != 0;
        bool missing = ((left | right) & 2) != 0;
        return joined == (independent ? 1 : 0) + (missing ? 2 : 0);
    }

    [Prove]
    public static bool ReturnedTable(int left, int right)
    {
        int joined = OwnershipRules.MeetTableFacts(left, right, false);
        int returned = OwnershipRules.MeetTableFacts(left, right, true);
        if (joined != (left & right & 7)) return false;
        return returned == (joined & 3);
    }

    // For slices of the same field on the same root, an unknown start
    // cannot establish separation. Empty intervals never overlap.
    [Prove]
    public static bool SliceOverlap(int parent, int offset, int count, int other, int size)
    {
        int first = OwnershipRules.SliceStart(parent, offset);
        long start = (long)parent + offset;
        bool unknown = parent < 0 || offset < 0 || start > int.MaxValue;
        if (first != (unknown ? -1L : start)) return false;
        bool overlap = count != 0 && size != 0 && (first < 0 || other < 0 || count < 0 || size < 0 ||
            !OwnershipRules.DisjointRanges(first, count, other, size));
        if (count == 0 || size == 0) return !overlap;
        if (unknown || other < 0 || count < 0 || size < 0) return overlap;
        return overlap == (start + count > other && (long)other + size > start);
    }

    // The header belongs to the next iteration. The back edge itself
    // still belongs to the current one.
    [Prove]
    public static bool IterationLoan(int header, int last, int target)
    {
        bool retained = !OwnershipRules.LeavesIteration(header, last, target);
        if (target == header) return !retained;
        return retained == (target >= header && target <= last);
    }
}
#endif
