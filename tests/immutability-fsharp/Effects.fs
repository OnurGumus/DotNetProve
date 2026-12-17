module Effects

open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

type Customer = { mutable Active: bool; mutable Credit: int }
type Account = { mutable Balance: int; mutable Tag: int }

[<MethodImpl(MethodImplOptions.NoInlining)>]
let add amount (account: Account) =
    account.Balance <- account.Balance + amount

// No postcondition names the customer or the tag. The write is two
// calls away from applyCredit (add and the generated Balance setter).
let applyCredit (customer: Customer) (ledger: Account) =
    Contract.Ensures(Contract.Result<bool>())
    if customer.Active then add customer.Credit ledger
    true

[<Prove>]
let preservesInputs (customer: Customer) (ledger: Account) =
    let tag, active, credit = ledger.Tag, customer.Active, customer.Credit
    applyCredit customer ledger |> ignore
    ledger.Tag = tag && customer.Active = active && customer.Credit = credit

let postTo (source: Account) (target: Account) =
    Contract.Ensures(target.Balance = source.Tag)
    add (source.Tag - target.Balance) target

[<Prove>]
let preservesSource (source: Account) (target: Account) =
    let before = source.Balance
    let tag = target.Tag
    postTo source target
    target.Tag = tag && (obj.ReferenceEquals(source, target) || source.Balance = before)

[<ProveFails("returns false")>]
let overlappingEffect () =
    let a = { Balance = 1; Tag = 4 }
    postTo a a
    a.Balance = 1

let choose (a: Account) (b: Account) useA =
    Contract.Ensures(Contract.Result<bool>())
    let selected = if useA then a else b
    selected.Balance <- 7
    true

[<Prove>]
let preservesTags (a: Account) (b: Account) useA =
    let x, y = a.Tag, b.Tag
    choose a b useA |> ignore
    a.Tag = x && b.Tag = y

[<ProveFails("returns false")>]
let secondEffect () =
    let a = { Balance = 0; Tag = 1 }
    let b = { Balance = 1; Tag = 2 }
    choose a b false |> ignore
    b.Balance = 1

// The contract says nothing about Balance. Only the inactive path
// guarantees that it still equals its value on entry.
[<Prove>]
let inactivePreservesBalance (customer: Customer) (ledger: Account) =
    let before = ledger.Balance
    let active = customer.Active
    applyCredit customer ledger |> ignore
    active || ledger.Balance = before

[<ProveFails("returns false")>]
let activeCanWrite () =
    let account = { Balance = 1; Tag = 0 }
    applyCredit { Active = true; Credit = 2 } account |> ignore
    account.Balance = 1

[<Prove>]
let unchosenAccount (a: Account) (b: Account) useA =
    let other = if useA then b else a
    let before = other.Balance
    choose a b useA |> ignore
    obj.ReferenceEquals(a, b) || other.Balance = before

[<ProveFails("returns false")>]
let sameTarget () =
    let a = { Balance = 1; Tag = 0 }
    choose a a false |> ignore
    a.Balance = 1

[<MethodImpl(MethodImplOptions.NoInlining)>]
let creditIfEnabled (ledger: Account) enabled =
    if enabled then add 1 ledger

[<MethodImpl(MethodImplOptions.NoInlining)>]
let guardedCredit (customer: Customer) (ledger: Account) =
    Contract.Ensures(Contract.Result<bool>())
    creditIfEnabled ledger customer.Active
    true

[<Prove>]
let nestedGuard (customer: Customer) (ledger: Account) =
    let before = ledger.Balance
    guardedCredit customer ledger |> ignore
    customer.Active || ledger.Balance = before

// The binding is stable. Only the selected balance can change and only
// while the customer is active. The two accounts may be the same.
[<Prove>]
let repeatCredit (customer: Customer) (left: Account) (right: Account) pickLeft n =
    Prove.Assume(n >= 0)
    let selected = if pickLeft then left else right
    let other = if pickLeft then right else left
    let tag, balance, active = selected.Tag, selected.Balance, customer.Active
    let untouched = other.Balance
    let mutable i = 0
    while i < n do
        Prove.Invariant(0 <= i && i <= n)
        Prove.Decreases(int64 n - int64 i)
        applyCredit customer selected |> ignore
        i <- i + 1
    selected.Tag = tag &&
    (active || selected.Balance = balance) &&
    (obj.ReferenceEquals(left, right) || other.Balance = untouched)

[<Prove>]
let repeatChoice (left: Account) (right: Account) pickLeft n =
    Prove.Assume(n >= 0)
    let other = if pickLeft then right else left
    let before = other.Balance
    let mutable i = 0
    while i < n do
        Prove.Invariant(0 <= i && i <= n)
        Prove.Decreases(int64 n - int64 i)
        choose left right pickLeft |> ignore
        i <- i + 1
    obj.ReferenceEquals(left, right) || other.Balance = before

[<ProveFails("returns false")>]
let repeatShared () =
    let account = { Balance = 0; Tag = 1 }
    let mutable i = 0
    while i < 2 do
        Prove.Invariant(0 <= i && i <= 2)
        Prove.Decreases(2L - int64 i)
        choose account account false |> ignore
        i <- i + 1
    account.Balance = 0

[<ProveFails("returns false")>]
let repeatActivation () =
    let customer = { Active = false; Credit = 1 }
    let account = { Balance = 0; Tag = 1 }
    let mutable i = 0
    while i < 2 do
        Prove.Invariant(0 <= i && i <= 2)
        Prove.Decreases(2L - int64 i)
        applyCredit customer account |> ignore
        customer.Active <- true
        i <- i + 1
    account.Balance = 0

// The binding to Account is fixed, while the account itself is mutable.
type Holder = { Active: bool; Account: Account }
type Branch = { Holder: Holder }

[<MethodImpl(MethodImplOptions.NoInlining)>]
let creditHolder (holder: Holder) =
    Contract.Ensures(Contract.Result<bool>())
    if holder.Active then add 1 holder.Account
    true

[<Prove>]
let nestedBalance (holder: Holder) =
    let account = holder.Account
    let balance, tag, active = account.Balance, account.Tag, holder.Active
    creditHolder holder |> ignore
    obj.ReferenceEquals(account, holder.Account) && holder.Active = active &&
    account.Tag = tag && (active || account.Balance = balance)

[<Prove>]
let nestedSibling (first: Holder) (second: Holder) =
    let before = second.Account.Balance
    creditHolder first |> ignore
    obj.ReferenceEquals(first.Account, second.Account) || second.Account.Balance = before

[<ProveFails("returns false")>]
let sharedChild () =
    let account = { Balance = 0; Tag = 42 }
    let first = { Active = true; Account = account }
    let second = { first with Active = false }
    creditHolder first |> ignore
    second.Account.Balance = 0

[<MethodImpl(MethodImplOptions.NoInlining)>]
let creditBranch (branch: Branch) =
    Contract.Ensures(Contract.Result<bool>())
    creditHolder branch.Holder |> ignore
    true

[<Prove>]
let nestedChain (branch: Branch) =
    let holder = branch.Holder
    let account = holder.Account
    let tag, balance, active = account.Tag, account.Balance, holder.Active
    creditBranch branch |> ignore
    account.Tag = tag && (active || account.Balance = balance)

[<Prove>]
let nestedLoop (holder: Holder) n =
    Prove.Assume(n >= 0)
    let tag, balance, active = holder.Account.Tag, holder.Account.Balance, holder.Active
    let mutable i = 0
    while i < n do
        Prove.Invariant(0 <= i && i <= n)
        Prove.Decreases(int64 n - int64 i)
        creditHolder holder |> ignore
        i <- i + 1
    holder.Account.Tag = tag && (active || holder.Account.Balance = balance)

// Two distinct holders can still refer to the same account.
[<ProveFails("returns false")>]
let nestedAlias (first: Holder) (second: Holder) =
    Prove.Assume(not (obj.ReferenceEquals(first, second)))
    let before = second.Account.Balance
    creditHolder first |> ignore
    second.Account.Balance = before

[<Prove>]
let nestedSelection (a: Holder) (b: Holder) chooseA =
    let selected = if chooseA then a else b
    let other = if chooseA then b else a
    let before = other.Account.Balance
    creditHolder selected |> ignore
    obj.ReferenceEquals(selected.Account, other.Account) || other.Account.Balance = before
