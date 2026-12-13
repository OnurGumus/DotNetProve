// The F# twin of tests/csharp/Account.cs: a class with mutable state, an
// object invariant and contracts on its members.
module Accounts

open System.Diagnostics.Contracts

type Account(limit: int) =
    do Contract.Requires(limit >= 0)
    let mutable balance = 0

    [<ContractInvariantMethod>]
    member private this.ObjectInvariant() =
        Contract.Invariant(balance >= 0)
        Contract.Invariant(balance <= limit)

    member this.Balance = balance
    member this.Limit = limit

    member this.Deposit(amount: int) =
        Contract.Requires(amount > 0 && amount <= limit - balance)
        // Double parentheses: F# reads `f(x = y)` as a named argument x.
        Contract.Ensures((balance = Contract.OldValue(balance) + amount))
        balance <- balance + amount

    member this.Withdraw(amount: int) =
        Contract.Requires(amount > 0 && amount <= balance)
        Contract.Ensures((balance = Contract.OldValue(balance) - amount))
        balance <- balance - amount

    // Forgets the limit: a deposit can push balance past it.
    [<ProveFails("breaks the invariant of Account")>]
    member this.DepositUnchecked(amount: int) =
        Contract.Requires(amount > 0)
        balance <- balance + amount

    member this.TryWithdraw(amount: int) =
        Contract.Requires(amount > 0)
        if amount > balance then false
        else
            this.Withdraw amount
            true

[<Prove>]
let neverNegative (acc: Account) (amount: int) =
    Prove.Assume(amount > 0)
    acc.TryWithdraw amount |> ignore
    acc.Balance >= 0 && acc.Balance <= acc.Limit

// Frame conditions: a's Withdraw can reach only a, so b's balance stays.
[<Prove>]
let withdrawLeavesOther (a: Account) (b: Account) =
    Prove.Assume(not (isNull (box a)) && not (isNull (box b)) && not (obj.ReferenceEquals(a, b)))
    Prove.Assume(a.Balance >= 5)
    let b0 = b.Balance
    a.Withdraw 5
    b.Balance = b0

// A union case without fields is a shared object in a static: reading it
// reaches nothing that can be written, so the frame still holds.
type Moved =
    | Moved
    | Stayed

let withdrawIfCan (acc: Account) (amount: int) =
    Contract.Requires(not (isNull (box acc)) && amount > 0)
    if amount <= acc.Balance then
        acc.Withdraw amount
        Moved
    else Stayed

[<Prove>]
let withdrawIfCanLeavesOther (a: Account) (b: Account) =
    Prove.Assume(not (isNull (box a)) && not (isNull (box b)) && not (obj.ReferenceEquals(a, b)))
    let b0 = b.Balance
    withdrawIfCan a 5 |> ignore
    b.Balance = b0

// A primary constructor can capture several arguments, including ldarg.s.
type Window(a: int, b: int, c: int, d: int) =
    do Contract.Requires(a <= b && b <= c && c <= d)
    member _.Bounds = a <= b && b <= c && c <= d
    [<ContractInvariantMethod>]
    member private w.Inv() = Contract.Invariant(w.Bounds)

[<Prove>]
let validWindow () = Window(0, 1, 2, 3).Bounds

[<ProveFails("breaks the Requires")>]
let reversedWindow () = Window(0, 1, 3, 2).Bounds

// Replaying the initial store during the exit pass would hide this write.
type Changed [<ProveFails("breaks its Ensures")>] (initial: int) =
    let mutable value = initial
    do Contract.Ensures((value = initial))
    do value <- initial + 1
    member _.Value = value

// Computed stores are outside the argument-copy prefix.
type Computed [<ProveFails("skipped: a contract block with a statement that writes memory")>] (initial: int) =
    let value = initial + 1
    do Contract.Requires(initial >= 0)
    member _.Value = value
