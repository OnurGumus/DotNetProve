module StartupOrder

open System.Diagnostics.Contracts

// The final values agree, but the invariant needs Limit while the file
// initializer is still constructing First. Replaying the final state
// alone must not let the caller trust the unproved initialization.
type Ticket =
    private
    | Number of int
    | Missing
    static let first = Number 9
    static let limit = 9
    static member First = first
    static member Limit = limit
    [<ContractInvariantMethod>]
    member private t.Valid() =
        Contract.Invariant(match t with Number n -> n <= Ticket.Limit | Missing -> true)

[<Prove>]
let orderCheck () =
    match Ticket.First with
    | Number n -> n = Ticket.Limit
    | Missing -> false
