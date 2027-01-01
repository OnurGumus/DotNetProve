namespace global

// A slot can have several origins after a branch. The low ten bits hold
// lifetime flags and the remaining bits identify parameters and array sites.
module private LifetimeBits =
    [<Literal>]
    let None = 0UL
    [<Literal>]
    let Outer = 1UL
    [<Literal>]
    let Row = 2UL
    [<Literal>]
    let Expired = 4UL
    [<Literal>]
    let Scope = 8UL
    [<Literal>]
    let ScopeAddress = 16UL
    [<Literal>]
    let Moved = 32UL
    [<Literal>]
    let Shared = 64UL
    [<Literal>]
    let Invalidated = 128UL
    [<Literal>]
    let Loan = 256UL
    [<Literal>]
    let Direct = 512UL
    [<Literal>]
    let Origins = 0xfffffffffffffc00UL

[<System.Flags>]
type Lifetime =
    | None = LifetimeBits.None
    | Outer = LifetimeBits.Outer
    | Row = LifetimeBits.Row
    | Expired = LifetimeBits.Expired
    | Scope = LifetimeBits.Scope
    | ScopeAddress = LifetimeBits.ScopeAddress
    | Moved = LifetimeBits.Moved
    | Shared = LifetimeBits.Shared
    | Invalidated = LifetimeBits.Invalidated
    | Loan = LifetimeBits.Loan
    | Direct = LifetimeBits.Direct
    | Origins = LifetimeBits.Origins

namespace DotNetProve.Core

module OwnershipRules =
    open System.Diagnostics.Contracts
    open LifetimeBits
#if CHECK_USAGE
    open DotNetProve.Core.Checks
#endif

    [<Literal>]
    let MaxOrigins = 54

#if SELF_PROOF
    [<SelfProof.NoThrow; SelfProof.NoAlloc; SelfProof.NoOverflow; SelfProof.Deterministic>]
#endif
    [<Pure>]
    let OriginBit slot =
        Contract.Requires(slot >= 0 && slot < MaxOrigins)
        Contract.Ensures((Contract.Result<uint64>() >>> 10) = (1UL <<< slot))
        Contract.Ensures((Contract.Result<uint64>() &&& ~~~Origins) = 0UL)
        1UL <<< (10 + slot)

    // A mutable loan can be reborrowed. Moving it would invalidate the lender.
    // At a join every possible origin must grant the requested permission.
#if SELF_PROOF
    [<SelfProof.NoThrow; SelfProof.NoAlloc; SelfProof.Deterministic>]
#endif
    [<Pure>]
    let CanTakeExclusive (value: uint64) loans move =
        Contract.Ensures(Contract.Result<bool>() =
            (value >= 1024UL &&
             (value &&& (Outer ||| Expired ||| Scope ||| ScopeAddress ||| Moved ||| Shared ||| Invalidated)) = 0UL &&
             (value &&& (Direct ||| Loan)) <> 0UL &&
             (not move || ((value &&& Loan) = 0UL && ((value &&& loans) >>> 10) = 0UL))))
        (value &&& Origins) <> 0UL && (value &&& (Direct ||| Loan)) <> 0UL &&
            (value &&& ~~~(Origins ||| Direct ||| Loan ||| Row)) = 0UL &&
            (not move || (value &&& (Loan ||| (loans &&& Origins))) = 0UL)

    // A field handoff must avoid cycles and keep arena storage within its row.
    // The caller checks permissions.
#if SELF_PROOF
    [<SelfProof.NoThrow; SelfProof.NoAlloc; SelfProof.Deterministic>]
#endif
    [<Pure>]
    let CanAttach (parent: uint64) child sameScope =
        Contract.Ensures(Contract.Result<bool>() =
            (((child &&& Row) = 0UL || (sameScope && (parent &&& Row) <> 0UL)) &&
             ((parent >>> 10) &&& (child >>> 10)) = 0UL))
        let forbidden =
            if sameScope && (parent &&& Row) <> 0UL then parent &&& Origins
            else (parent &&& Origins) ||| Row
        (child &&& forbidden) = 0UL

    // A use of the root or a new exclusive projection ends earlier mutable views.
#if SELF_PROOF
    [<SelfProof.NoThrow; SelfProof.NoAlloc; SelfProof.Deterministic>]
#endif
    [<Pure>]
    let EndLoan (alias: uint64) roots =
        Contract.Ensures((Contract.Result<uint64>() &&& ~~~Invalidated) = (alias &&& ~~~Invalidated))
        Contract.Ensures(((Contract.Result<uint64>() &&& Invalidated) <> 0UL) =
            ((alias &&& Invalidated) <> 0UL || ((alias &&& Loan) <> 0UL && ((alias &&& roots) >>> 10) <> 0UL)))
        if (alias &&& Loan) <> 0UL && (alias &&& roots &&& Origins) <> 0UL then alias ||| Invalidated
        else alias

#if SELF_PROOF
    [<SelfProof.NoThrow; SelfProof.NoAlloc; SelfProof.Deterministic>]
#endif
    [<Pure>]
    let AfterOwnerUse (alias: uint64) owner move =
        Contract.Ensures((Contract.Result<uint64>() &&& alias) = alias)
        Contract.Ensures((Contract.Result<uint64>() &&& ~~~(Moved ||| Invalidated)) =
            (alias &&& ~~~(Moved ||| Invalidated)))
        Contract.Ensures(((Contract.Result<uint64>() &&& Moved) <> 0UL) =
            ((alias &&& Moved) <> 0UL || (move && ((alias &&& owner) >>> 10) <> 0UL)))
        Contract.Ensures(((Contract.Result<uint64>() &&& Invalidated) <> 0UL) =
            ((alias &&& Invalidated) <> 0UL ||
             (not move && (alias &&& Shared) <> 0UL && ((alias &&& owner) >>> 10) <> 0UL)))
        if (alias &&& owner &&& Origins) = 0UL then alias
        elif move then alias ||| Moved
        elif (alias &&& Shared) <> 0UL then alias ||| Invalidated
        else alias

#if SELF_PROOF
    [<SelfProof.NoThrow; SelfProof.NoAlloc; SelfProof.Deterministic>]
#endif
    [<Pure>]
    let WithinBorrowSources (value: uint64) declared =
        Contract.Ensures(Contract.Result<bool>() =
            ((value &&& Outer) = 0UL && value >= 1024UL && ((value &&& declared) >>> 10) = (value >>> 10)))
        let sources = value &&& Origins
        sources <> 0UL && (sources &&& ~~~declared) = 0UL && (value &&& Outer) = 0UL

    // Bit 0 certifies independence on every incoming path. Bit 1 records
    // whether any incoming path still owes a replacement.
#if SELF_PROOF
    [<SelfProof.NoThrow; SelfProof.NoAlloc; SelfProof.Deterministic>]
#endif
    [<Pure>]
    let JoinFieldFacts (left: int) right =
        Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= 3)
        Contract.Ensures(((Contract.Result<int>() &&& 1) <> 0) = ((left &&& 1) <> 0 && (right &&& 1) <> 0))
        Contract.Ensures(((Contract.Result<int>() &&& 2) <> 0) = ((left &&& 2) <> 0 || (right &&& 2) <> 0))
        (left &&& right &&& 1) ||| ((left ||| right) &&& 2)

#if SELF_PROOF
    [<SelfProof.NoThrow; SelfProof.NoAlloc; SelfProof.Deterministic>]
#endif
    [<Pure>]
    let SingleRoot (value: uint64) =
        Contract.Ensures(Contract.Result<bool>() =
            (value >= 1024UL && ((value >>> 10) &&& (0UL - (value >>> 10))) = (value >>> 10)))
        let roots = value &&& Origins
        roots <> 0UL && (roots &&& (roots - 1UL)) = 0UL

    // Empty slices never conflict. Widen before adding so invalid endpoints
    // cannot wrap into the other slice.
#if SELF_PROOF
    [<SelfProof.NoThrow; SelfProof.NoAlloc; SelfProof.NoOverflow; SelfProof.Deterministic>]
#endif
    [<Pure>]
    let DisjointRanges first count other size =
        Contract.Requires(first >= 0 && count >= 0 && other >= 0 && size >= 0)
        Contract.Ensures(Contract.Result<bool>() =
            (count = 0 || size = 0 || (if first <= other then other - first >= count else first - other >= size)))
        count = 0 || size = 0 || int64 first + int64 count <= int64 other || int64 other + int64 size <= int64 first

    // Each path must return a known range with the declared permission.
    // A join may add range origins and arena provenance.
#if SELF_PROOF
    [<SelfProof.NoThrow; SelfProof.NoAlloc; SelfProof.Deterministic>]
#endif
    [<Pure>]
    let MatchesSpan (value: uint64) ranges writable =
        Contract.Ensures(Contract.Result<bool>() =
            (value >= 1024UL && ((value &&& ranges) >>> 10) = (value >>> 10) &&
             (value &&& (Outer ||| Expired ||| Scope ||| ScopeAddress ||| Moved ||| Invalidated ||| Direct)) = 0UL &&
             ((value &&& Loan) <> 0UL) = writable && ((value &&& Shared) <> 0UL) <> writable))
        let allowed = (ranges &&& Origins) ||| Row
        (value &&& Origins) <> 0UL && (value &&& ~~~allowed) = (if writable then Loan else Shared)

    // A negative offset means unknown provenance. An overflowing sum cannot
    // establish disjoint storage either.
#if SELF_PROOF
    [<SelfProof.NoThrow; SelfProof.NoAlloc; SelfProof.NoOverflow; SelfProof.Deterministic>]
#endif
    [<Pure>]
    let SliceStart parent offset =
        Contract.Ensures(int64 (Contract.Result<int>()) =
            (if parent < 0 || offset < 0 || int64 parent + int64 offset > int64 System.Int32.MaxValue then -1L
             else int64 parent + int64 offset))
        if parent < 0 || offset < 0 || offset > System.Int32.MaxValue - parent then -1
        else parent + offset

    // Landing on the header starts the next iteration. The back edge is
    // still part of the current iteration.
#if SELF_PROOF
    [<SelfProof.NoThrow; SelfProof.NoAlloc; SelfProof.NoOverflow; SelfProof.Deterministic>]
#endif
    [<Pure>]
    let LeavesIteration (header: int) (last: int) (target: int) =
        Contract.Ensures(Contract.Result<bool>() =
            not (int64 target - int64 header > 0L && int64 last - int64 target >= 0L))
        target <= header || target > last

    // Relocation ends both kinds of view, including a zero-length slice.
    // Direct aliases retain ownership of the collection.
#if SELF_PROOF
    [<SelfProof.NoThrow; SelfProof.NoAlloc; SelfProof.Deterministic>]
#endif
    [<Pure>]
    let AfterStorageChange (alias: uint64) (affected: uint64) =
        Contract.Ensures((Contract.Result<uint64>() &&& ~~~Invalidated) = (alias &&& ~~~Invalidated))
        Contract.Ensures(((Contract.Result<uint64>() &&& Invalidated) <> 0UL) =
            ((alias &&& Invalidated) <> 0UL || ((alias &&& Loan) <> 0UL || (alias &&& Shared) <> 0UL) &&
             ((alias >>> 10) &&& (affected >>> 10)) <> 0UL))
        if (alias &&& (Loan ||| Shared)) <> 0UL && (alias &&& affected &&& Origins) <> 0UL then alias ||| Invalidated
        else alias

    // A child can be shared by several slots or keys. Preserve its possible
    // sources and arena lifetime without granting write permission.
#if SELF_PROOF
    [<SelfProof.NoThrow; SelfProof.NoAlloc; SelfProof.Deterministic>]
#endif
    [<Pure>]
    let SharedProjection (source: uint64) =
        Contract.Ensures((Contract.Result<uint64>() >>> 10) = (source >>> 10))
        Contract.Ensures((Contract.Result<uint64>() &&& Row) = (source &&& Row))
        Contract.Ensures((Contract.Result<uint64>() &&& ~~~(Origins ||| Row)) = Shared)
        (source &&& (Origins ||| Row)) ||| Shared

    // Each guarantee must hold on all incoming paths. The callee's allocation
    // context cannot establish storage in the caller's row.
#if SELF_PROOF
    [<SelfProof.NoThrow; SelfProof.NoAlloc; SelfProof.Deterministic>]
#endif
    [<Pure>]
    let MeetTableFacts (left: int) right returning =
        Contract.Ensures((Contract.Result<int>() &&& ~~~7) = 0)
        Contract.Ensures(((Contract.Result<int>() &&& 1) <> 0) = ((left &&& 1) <> 0 && (right &&& 1) <> 0))
        Contract.Ensures(((Contract.Result<int>() &&& 2) <> 0) = ((left &&& 2) <> 0 && (right &&& 2) <> 0))
        Contract.Ensures(((Contract.Result<int>() &&& 4) <> 0) = (not returning && (left &&& 4) <> 0 && (right &&& 4) <> 0))
        left &&& right &&& (if returning then 3 else 7)

    // Removal transfers ownership only when the entire item graph is
    // independent of the remaining collection. Keep the arena bit.
#if SELF_PROOF
    [<SelfProof.NoThrow; SelfProof.NoAlloc; SelfProof.Deterministic>]
#endif
    [<Pure>]
    let RemovedElement (container: uint64) (site: uint64) independent =
        Contract.Ensures((Contract.Result<uint64>() >>> 10) = (if independent then site >>> 10 else container >>> 10))
        Contract.Ensures((Contract.Result<uint64>() &&& Row) = (container &&& Row))
        Contract.Ensures((Contract.Result<uint64>() &&& ~~~(Origins ||| Row)) = (if independent then Direct else Shared))
        (container &&& Row) ||| (if independent then (site &&& Origins) ||| Direct else (container &&& Origins) ||| Shared)
