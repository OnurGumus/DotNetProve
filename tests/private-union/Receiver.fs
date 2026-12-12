module Receiver
open System.Diagnostics.Contracts

// A union receiver can occupy several pooled regions. Wrapping an
// unfinished receiver must not supply its missing entry invariant.
type WrappedReading =
    private
    | Sample of n: int
    | Absent
    [<ContractInvariantMethod>]
    member private r.Inv() =
        Contract.Invariant(match r with Sample n -> n >= 0 | Absent -> true)

    [<ProveFails("the WrappedReading it returns breaks its invariant")>]
    member private r.WrapSelf() =
        Contract.Requires(true)
        let wrapper = ReadingWrapper(r)
        wrapper.Item
and ReadingWrapper(item: WrappedReading) =
    member val Item = item
