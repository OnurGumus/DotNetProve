// The F# twin of tests/csharp/Account.cs: a class with mutable state, an
// object invariant and contracts on its members.
module Accounts

open System.Diagnostics.Contracts

// An explicit constructor: a primary one (type Account(limit) = ...) stores
// limit in a field before its `do Contract.Requires`, and the prover doesn't
// take writes inside a contract block yet (issue #9).
type Account =
    val mutable private balance: int
    val private limit: int

    new(limit: int) =
        Contract.Requires(limit >= 0)
        { balance = 0; limit = limit }

    [<ContractInvariantMethod>]
    member private this.ObjectInvariant() =
        Contract.Invariant(this.balance >= 0)
        Contract.Invariant(this.balance <= this.limit)

    member this.Balance = this.balance
    member this.Limit = this.limit

    member this.Deposit(amount: int) =
        Contract.Requires(amount > 0 && amount <= this.limit - this.balance)
        // Double parentheses: F# reads `f(x = y)` as a named argument x.
        Contract.Ensures((this.balance = Contract.OldValue(this.balance) + amount))
        this.balance <- this.balance + amount

    member this.Withdraw(amount: int) =
        Contract.Requires(amount > 0 && amount <= this.balance)
        Contract.Ensures((this.balance = Contract.OldValue(this.balance) - amount))
        this.balance <- this.balance - amount

    // Forgets the limit: a deposit can push balance past it.
    [<ProveFails("breaks the invariant of Account")>]
    member this.DepositUnchecked(amount: int) =
        Contract.Requires(amount > 0)
        this.balance <- this.balance + amount

    member this.TryWithdraw(amount: int) =
        Contract.Requires(amount > 0)
        if amount > this.balance then false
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
