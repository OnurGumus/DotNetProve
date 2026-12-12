// ResizeArray (List<T>) of numbers in F#: an account keeping its history.
module Lists
open System.Diagnostics.Contracts

type Account() =
    let mutable balance = 0L
    let history = ResizeArray<int64>()
    member _.Balance = balance
    member _.Entries = history.Count
    member _.Deposit(amount: int64) =
        Contract.Requires(amount > 0L && amount <= System.Int64.MaxValue - balance)
        Contract.Requires(history.Count < 1000)
        Contract.Ensures((balance = Contract.OldValue(balance) + amount))
        history.Add amount
        balance <- balance + amount

[<Prove>]
let added () =
    let l = ResizeArray<int>()
    l.Add 1
    l.Add 2
    l.Count = 2 && l.[1] = 2

[<ProveFails("indexes a list out of range")>]
let pastEnd (l: ResizeArray<int>) =
    let v = l.[l.Count]
    v = v

[<Prove>]
let countNonNeg (l: ResizeArray<int64>) = l.Count >= 0
