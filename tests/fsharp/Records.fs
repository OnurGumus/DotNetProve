// The F# twin of tests/csharp/Records.cs: a record with a private
// representation, an invariant, a checked Create and copy-and-update.
module Records
open System.Diagnostics.Contracts

// Private representation: only this module's code makes one, through create.
type Range =
    private { lo: int; hi: int }
    [<ContractInvariantMethod>]
    member private r.ObjectInvariant() = Contract.Invariant(r.lo <= r.hi)
    member r.Lo = r.lo
    member r.Hi = r.hi

    static member Create(lo: int, hi: int) =
        Contract.Requires(lo <= hi)
        { lo = lo; hi = hi }

    // Copy-and-update must keep it too.
    member r.WithHi(hi: int) =
        Contract.Requires(hi >= r.lo)
        { r with hi = hi }

    // Forgets the Requires.
    [<ProveFails("new Range breaks its invariant")>]
    static member CreateUnchecked(lo: int, hi: int) = { lo = lo; hi = hi }

[<Prove>]
let rangeOk (r: Range) = r.Lo <= r.Hi

[<Prove>]
let made (a: int) =
    Prove.Assume(a < System.Int32.MaxValue)
    let r = Range.Create(a, a + 1)
    r.Lo <= r.Hi
