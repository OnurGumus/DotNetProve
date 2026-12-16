module Hierarchy

open System.Diagnostics.Contracts

[<ContractClass(typeof<PriceContract>)>]
type IPrice =
    abstract Quote: int -> int

and [<AbstractClass; ContractClassFor(typeof<IPrice>)>] PriceContract() =
    interface IPrice with
        member _.Quote amount =
            Contract.Requires(amount >= 0)
            Contract.Ensures(Contract.Result<int>() = amount)
            0

type ExactPrice() =
    interface IPrice with
        member _.Quote amount = amount

type WrongPrice() =
    interface IPrice with
        [<ProveFails("breaks the Ensures of")>]
        member _.Quote amount = if amount = 5 then 0 else amount

[<AbstractClass>]
type Balance() =
    let mutable value = 0
    member _.Value = value
    member internal _.Set n = Contract.Requires(n >= 0); value <- n
    [<ContractInvariantMethod>]
    member private _.Valid() = Contract.Invariant(value >= 0)

type Wallet() =
    inherit Balance()
    member this.Reset() = this.Set 0

[<Prove>]
let neverNegative (wallet: Wallet) = wallet.Value >= 0

type StrictPrice() =
    interface IPrice with
        [<ProveFails("requires more than")>]
        member _.Quote amount =
            Contract.Requires(amount > 0)
            amount

type InvalidWallet() =
    inherit Balance()
    let mutable limit = 10
    [<ContractInvariantMethod>]
    member private _.Limit() = Contract.Invariant(limit <= 10)
    [<ProveFails("breaks the invariant")>]
    member _.BreakLimit() = limit <- 11

// The active payload remains the caller's object throughout the call.
[<Sealed>]
type Meter =
    val mutable private Count: int
    new () = { Count = 0 }

    [<ContractInvariantMethod>]
    member private this.Valid() = Contract.Invariant(this.Count >= 0)

    [<Prove>]
    static member Read(input: Meter option) =
        match input with None -> true | Some m -> m.Count >= 0

    [<ProveFails("breaks the invariant of argument")>]
    static member Break(input: Meter option) =
        match input with None -> () | Some m -> m.Count <- -1

    [<ProveFails("breaks the invariant of argument")>]
    static member BreakValue(input: Meter voption) =
        match input with ValueNone -> () | ValueSome m -> m.Count <- -1

    [<ProveFails("breaks the invariant of argument")>]
    static member BreakOk(input: Result<Meter, int>) =
        match input with Error _ -> () | Ok m -> m.Count <- -1

    [<ProveFails("breaks the invariant of argument")>]
    static member BreakError(input: Result<int, Meter>) =
        match input with Ok _ -> () | Error m -> m.Count <- -1

    static member Clear(input: Meter option) =
        Contract.Requires(Option.isSome input)
        match input with None -> () | Some m -> m.Count <- 0

    [<Prove>]
    static member AfterCall(input: Meter option) =
        match input with
        | None -> true
        | Some m ->
            Meter.Clear(input)
            m.Count >= 0

    [<ProveFails("before passing it to")>]
    static member InvalidCall(m: Meter) =
        m.Count <- -1
        Meter.Clear(Some m)

    // A public writer needs checking even without a proof annotation.
    static member ResetValue(input: Meter voption) =
        match input with ValueNone -> () | ValueSome m -> m.Count <- 0
