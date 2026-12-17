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

// A contracted helper can write its destination. An immutable request
// carries no path to writable storage, even through a nested record.
type Rate = { Amount: int }
type Request = { Rate: Rate; Approved: bool }
type Ledger = { mutable Posted: int }

let post (request: Request) (ledger: Ledger) =
    Contract.Ensures((ledger.Posted = request.Rate.Amount))
    ledger.Posted <- request.Rate.Amount

[<Prove>]
let preservesRequest (request: Request) (ledger: Ledger) =
    let amount = request.Rate.Amount
    let approved = request.Approved
    post request ledger
    request.Approved = approved && request.Rate.Amount = amount &&
        ledger.Posted = amount

[<ProveFails("returns false")>]
let changedDestination () =
    let ledger = { Posted = 0 }
    post { Rate = { Amount = 3 }; Approved = true } ledger
    ledger.Posted = 0

// A getter-only outer record can still contain a writable reference.
type Batch = { Destination: Ledger }

let clear (batch: Batch) =
    Contract.Ensures((batch.Destination.Posted = 0))
    batch.Destination.Posted <- 0

[<ProveFails("returns false")>]
let changedThroughAlias () =
    let ledger = { Posted = 3 }
    clear { Destination = ledger }
    ledger.Posted = 3

// Updating the outer record shares Rate with the original on both paths.
[<Prove>]
let postCopy (request: Request) (ledger: Ledger) (approve: bool) =
    let amount = request.Rate.Amount
    let approved = request.Approved
    let next = if approve then { request with Approved = true } else request
    post next ledger
    request.Approved = approved && next.Approved = (approve || approved) &&
        request.Rate.Amount = amount && ledger.Posted = amount

type Buffer = { Values: int[] }

let clearFirst (buffer: Buffer) =
    Contract.Requires(buffer.Values.Length > 0)
    Contract.Ensures((buffer.Values[0] = 0))
    buffer.Values[0] <- 0

[<ProveFails("returns false")>]
let changedArray () =
    let items = [| 3 |]
    clearFirst { Values = items }
    items[0] = 3
