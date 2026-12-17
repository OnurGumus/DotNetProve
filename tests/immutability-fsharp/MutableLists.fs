module MutableLists

open Effects
open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

// The list spine is immutable. Its elements can be the same mutable object.
[<Prove>]
let listUpdate (accounts: Account list) i j =
    Prove.Assume(0 <= i && i < accounts.Length && 0 <= j && j < accounts.Length)
    let target = accounts.[i]
    let other = accounts.[j]
    let balance, tag = other.Balance, other.Tag
    target.Balance <- balance + 1
    let same = obj.ReferenceEquals(target, other)
    accounts.[i].Balance = balance + 1 && accounts.[j].Tag = tag &&
    accounts.[j].Balance = (if same then balance + 1 else balance)

[<ProveFails("returns false")>]
let positionsAlias (accounts: Account list) =
    Prove.Assume(accounts.Length = 2)
    let before = accounts.[1].Balance
    accounts.Head.Balance <- before + 1
    accounts.[1].Balance = before

[<Prove>]
let otherList (xs: Account list) (ys: Account list) i j =
    Prove.Assume(0 <= i && i < xs.Length && 0 <= j && j < ys.Length)
    let before = ys.[j].Tag
    xs.[i].Tag <- before + 1
    ys.[j].Tag = (if obj.ReferenceEquals(xs.[i], ys.[j]) then before + 1 else before)

[<ProveFails("returns false")>]
let crossListAlias (xs: Account list) (ys: Account list) =
    Prove.Assume(xs.Length = 1 && ys.Length = 1)
    let before = ys.Head.Tag
    xs.Head.Tag <- before + 1
    ys.Head.Tag = before

[<Prove>]
let reverseUpdate (accounts: Account list) i =
    Prove.Assume(0 <= i && i < accounts.Length)
    let projected = accounts |> List.map id |> List.rev
    projected.[accounts.Length - 1 - i].Tag <- 7
    accounts.[i].Tag = 7

[<Prove>]
let listExternal (accounts: Account list) (externalAccount: Account) i =
    Prove.Assume(0 <= i && i < accounts.Length)
    let before = accounts.[i].Balance
    externalAccount.Balance <- before + 1
    accounts.[i].Balance =
        (if obj.ReferenceEquals(accounts.[i], externalAccount) then before + 1 else before)

[<ProveFails("returns false")>]
let externalAlias (accounts: Account list) (account: Account) =
    Prove.Assume(accounts.Length = 1)
    let before = account.Tag
    accounts.Head.Tag <- before + 1
    account.Tag = before

[<Prove>]
let nullableEntry (accounts: (Account | null) list) =
    match List.tryHead accounts with
    | None -> accounts.IsEmpty
    | Some a ->
        if isNull a then obj.ReferenceEquals(accounts.Head, null)
        else
            let account = nonNull a
            account.Tag <- 7
            obj.ReferenceEquals(accounts.Head, account) && account.Tag = 7

type Portfolio = { Accounts: Account list }

[<Prove>]
let listField (portfolio: Portfolio) i =
    let accounts = portfolio.Accounts
    Prove.Assume(0 <= i && i < accounts.Length)
    accounts.[i].Balance <- 7
    portfolio.Accounts.[i].Balance = 7

[<ProveFails("returns false")>]
let fieldAlias (portfolio: Portfolio) (account: Account) =
    Prove.Assume(portfolio.Accounts.Length = 1)
    let tag = account.Tag
    portfolio.Accounts.Head.Tag <- tag + 1
    account.Tag = tag

[<MethodImpl(MethodImplOptions.NoInlining)>]
let borrowAt (accounts: Account list) i =
    Contract.Requires(0 <= i && i < accounts.Length)
    accounts.[i]

[<Prove>]
let listBorrow (accounts: Account list) i =
    Prove.Assume(0 <= i && i < accounts.Length)
    let account = borrowAt accounts i
    account.Balance <- 7
    obj.ReferenceEquals(account, accounts.[i]) && accounts.[i].Balance = 7

[<MethodImpl(MethodImplOptions.NoInlining)>]
let postAt (accounts: Account list) i =
    Contract.Requires(0 <= i && i < accounts.Length)
    Contract.Ensures(accounts.[i].Balance = 7)
    let target = borrowAt accounts i
    target.Balance <- 7

[<Prove>]
let listFrame (accounts: Account list) i (other: Account) =
    Prove.Assume(0 <= i && i < accounts.Length)
    let tag, balance = other.Tag, other.Balance
    let targetTag = accounts.[i].Tag
    postAt accounts i
    other.Tag = tag && accounts.[i].Tag = targetTag &&
    other.Balance = (if obj.ReferenceEquals(other, accounts.[i]) then 7 else balance)

[<ProveFails("returns false")>]
let listWriteAlias (accounts: Account list) (other: Account) =
    Prove.Assume(accounts.Length = 1 && other.Balance = 0)
    postAt accounts 0
    other.Balance = 0

// Reorder the parameters and reuse the same summary with a different index.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let postIndex i (accounts: Account list) =
    Contract.Requires(0 <= i && i < accounts.Length)
    postAt accounts i

[<Prove>]
let otherIndex (accounts: Account list) i j =
    Prove.Assume(0 <= i && i < accounts.Length && 0 <= j && j < accounts.Length)
    let other = accounts.[j]
    let before = other.Balance
    postIndex i accounts
    obj.ReferenceEquals(accounts.[i], other) || other.Balance = before

[<ProveFails("returns false")>]
let remappedAlias (accounts: Account list) =
    Prove.Assume(accounts.Length = 2 && accounts.[1].Balance = 0)
    postIndex 1 accounts
    accounts.[1].Balance = 0

[<MethodImpl(MethodImplOptions.NoInlining)>]
let postHead (accounts: Account list) =
    Contract.Requires(accounts.Length > 0)
    accounts.Head.Balance <- 9

[<Prove>]
let listHead (accounts: Account list) =
    Prove.Assume(accounts.Length > 0)
    let tag = accounts.Head.Tag
    postHead accounts
    accounts.Head.Tag = tag

[<MethodImpl(MethodImplOptions.NoInlining)>]
let postLast (accounts: Account list) =
    Contract.Requires(accounts.Length > 0)
    accounts.[accounts.Length - 1].Tag <- 7

// An index computed from the length is outside the summary language.
[<ProveFails("returns false")>]
let unknownIndex (accounts: Account list) (account: Account) =
    Prove.Assume(accounts.Length = 1 && obj.ReferenceEquals(account, accounts.Head))
    let tag = account.Tag
    postLast accounts
    account.Tag = tag

[<System.Diagnostics.Contracts.Pure; ProveFails("violates [Pure]")>]
let impureListWrite (accounts: Account list) =
    if not accounts.IsEmpty then accounts.Head.Tag <- 1
    true

[<MethodImpl(MethodImplOptions.NoInlining)>]
let updateHolder (holders: Holder list) i =
    Contract.Requires(0 <= i && i < holders.Length)
    let holder = List.item i holders
    if holder.Active then holder.Account.Tag <- 7

[<Prove>]
let listHolder (holders: Holder list) i (other: Account) =
    Prove.Assume(0 <= i && i < holders.Length)
    let holder = holders.[i]
    let tag, balance = other.Tag, other.Balance
    updateHolder holders i
    other.Balance = balance &&
    ((holder.Active && obj.ReferenceEquals(holder.Account, other)) || other.Tag = tag)

[<ProveFails("returns false")>]
let listHolderAlias (holders: Holder list) (other: Account) =
    Prove.Assume(holders.Length = 1 && holders.Head.Active &&
                 obj.ReferenceEquals(holders.Head.Account, other) && other.Tag = 0)
    updateHolder holders 0
    other.Tag = 0

// Forget writes to an unknown target even when an earlier one is known.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let updateBothEnds (accounts: Account list) =
    Contract.Requires(accounts.Length > 0)
    accounts.Head.Tag <- 1
    accounts.[accounts.Length - 1].Balance <- 7

[<ProveFails("returns false")>]
let laterUnknownIndex (accounts: Account list) =
    Prove.Assume(accounts.Length = 2 && accounts.[1].Balance = 0)
    updateBothEnds accounts
    accounts.[1].Balance = 0

[<ProveFails("indexes a list out of range")>]
let writePastEnd (accounts: Account list) =
    accounts.[accounts.Length].Tag <- 7
    true
