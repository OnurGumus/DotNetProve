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
