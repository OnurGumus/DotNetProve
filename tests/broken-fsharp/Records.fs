// The F# twin of tests/broken/Records.cs: a public record can't keep an
// invariant (anyone can write { Lo = 1; Hi = 0 }), so its constructor is
// reported. The prover's exit code here is 1.
module Records
open System.Diagnostics.Contracts

type Range =
    { Lo: int; Hi: int }
    [<ContractInvariantMethod>]
    member private r.ObjectInvariant() = Contract.Invariant(r.Lo <= r.Hi)

// A mutable public field: its setter is reported too.
type Gauge =
    { mutable Level: int }
    [<ContractInvariantMethod>]
    member private g.ObjectInvariant() = Contract.Invariant(g.Level >= 0)
