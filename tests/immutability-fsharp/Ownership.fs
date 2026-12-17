module Ownership

open Effects
open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

// The contracts say nothing about identity. A stable binding can name
// either a fresh record or a shared account returned by a helper.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let freshAccount (source: Account) =
    Contract.Ensures(Contract.Result<Account>().Balance = source.Balance)
    { source with Tag = 1 }

[<Prove>]
let ownedCopy (source: Account) =
    let before = source.Balance
    let copy = freshAccount source
    let another = freshAccount source
    copy.Balance <- before + 1
    not (obj.ReferenceEquals(copy, source)) &&
    source.Balance = before && another.Balance = before

[<MethodImpl(MethodImplOptions.NoInlining)>]
let borrowAccount (holder: Holder) =
    Contract.Requires(true)
    holder.Account

[<Prove>]
let update (holder: Holder) =
    let before = holder.Account.Balance
    let copy = freshAccount holder.Account
    let alias = borrowAccount holder
    copy.Balance <- 0
    let preserved = holder.Account.Balance = before
    alias.Balance <- 7
    preserved && holder.Account.Balance = 7 && copy.Balance = 0

[<Prove>]
let borrowedChild (holder: Holder) =
    let alias = borrowAccount holder
    alias.Balance <- 7
    obj.ReferenceEquals(alias, holder.Account) && holder.Account.Balance = 7

[<ProveFails("returns false")>]
let borrowedIsShared () =
    let holder = { Active = true; Account = { Balance = 1; Tag = 2 } }
    let alias = borrowAccount holder
    alias.Balance <- 7
    holder.Account.Balance = 1

[<MethodImpl(MethodImplOptions.NoInlining)>]
let lend (a: Account) (b: Account) first =
    Contract.Requires(true)
    if first then a else b

[<Prove>]
let borrowedChoice (a: Account) (b: Account) first =
    let selected = lend a b first
    let other = if first then b else a
    let before = other.Balance
    selected.Balance <- 7
    obj.ReferenceEquals(selected, (if first then a else b)) &&
    (obj.ReferenceEquals(a, b) || other.Balance = before)

[<MethodImpl(MethodImplOptions.NoInlining)>]
let writeBorrowed (holder: Holder) =
    Contract.Ensures(Contract.Result<bool>())
    let alias = borrowAccount holder
    alias.Balance <- 7
    true

[<Prove>]
let borrowedFrame (holder: Holder) =
    let tag = holder.Account.Tag
    writeBorrowed holder |> ignore
    holder.Account.Tag = tag

[<ProveFails("returns false")>]
let borrowedWrite () =
    let holder = { Active = false; Account = { Balance = 1; Tag = 2 } }
    writeBorrowed holder |> ignore
    holder.Account.Balance = 1

// Both branches allocate a holder. Only one allocates its account.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let copyHolder (source: Holder) deep =
    Contract.Requires(true)
    let child = if deep then freshAccount source.Account else source.Account
    { source with Active = false; Account = child }

[<Prove>]
let nestedCopy (source: Holder) deep =
    let before = source.Account.Balance
    let copy = copyHolder source deep
    copy.Account.Balance <- before + 1
    not (obj.ReferenceEquals(source, copy)) &&
    (obj.ReferenceEquals(copy.Account, source.Account) = not deep) &&
    source.Account.Balance = (if deep then before else before + 1)

[<MethodImpl(MethodImplOptions.NoInlining)>]
let deactivate (source: Holder) =
    Contract.Ensures(not (Contract.Result<Holder>().Active))
    { source with Active = false }

[<Prove>]
let shallowCopy (source: Holder) =
    let copy = deactivate source
    not copy.Active && not (obj.ReferenceEquals(copy, source)) &&
    obj.ReferenceEquals(copy.Account, source.Account)

[<ProveFails("returns false")>]
let shallowSharesChild () =
    let source = { Active = true; Account = { Balance = 1; Tag = 0 } }
    let copy = deactivate source
    copy.Account.Balance <- 7
    source.Account.Balance = 1

[<MethodImpl(MethodImplOptions.NoInlining)>]
let wrapCopy (source: Holder) deep =
    Contract.Requires(true)
    { Holder = copyHolder source deep }

[<Prove>]
let twoLevels (source: Holder) deep =
    let a = wrapCopy source deep
    let b = wrapCopy source true
    let before = b.Holder.Account.Tag
    a.Holder.Account.Tag <- before + 1
    not (obj.ReferenceEquals(a.Holder, b.Holder)) &&
    (obj.ReferenceEquals(a.Holder.Account, source.Account) = not deep) &&
    b.Holder.Account.Tag = before

[<MethodImpl(MethodImplOptions.NoInlining)>]
let writeCopy (source: Holder) deep =
    Contract.Requires(true)
    let copy = copyHolder source deep
    copy.Account.Tag <- 7

[<Prove>]
let copyFrame (source: Holder) deep =
    let tag, balance = source.Account.Tag, source.Account.Balance
    writeCopy source deep
    source.Account.Balance = balance && (not deep || source.Account.Tag = tag)

[<ProveFails("returns false")>]
let shallowWrite () =
    let source = { Active = true; Account = { Balance = 1; Tag = 0 } }
    writeCopy source false
    source.Account.Tag = 0

type Wallet = { mutable Current: Account; Original: Account }

[<MethodImpl(MethodImplOptions.NoInlining)>]
let makeWallet (source: Account) separate =
    Contract.Requires(true)
    let wallet = { Current = source; Original = source }
    let alias = wallet
    if separate then alias.Current <- freshAccount source
    wallet

[<Prove>]
let ownedWallet (source: Account) separate =
    let wallet = makeWallet source separate
    let before = source.Tag
    wallet.Current.Tag <- before + 1
    obj.ReferenceEquals(wallet.Original, source) &&
    obj.ReferenceEquals(wallet.Current, source) = not separate &&
    wallet.Original.Tag = (if separate then before else before + 1)

[<ProveFails("returns false")>]
let ownedWalletSharesOriginal () =
    let source = { Balance = 5; Tag = 0 }
    let wallet = makeWallet source false
    wallet.Current.Tag <- 7
    source.Tag = 0

[<MethodImpl(MethodImplOptions.NoInlining)>]
let markWallet (source: Account) separate =
    Contract.Requires(true)
    let wallet = makeWallet source separate
    wallet.Current.Tag <- 7

[<Prove>]
let ownedWalletFrame (source: Account) separate =
    let before, balance = source.Tag, source.Balance
    markWallet source separate
    source.Balance = balance && (not separate || source.Tag = before)

[<ProveFails("returns false")>]
let ownedWalletWrite () =
    let source = { Balance = 5; Tag = 0 }
    markWallet source false
    source.Tag = 0

// This receiver can be caller-owned. Treating the store as a local
// initialization would hide the change from the caller.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let replaceCurrent (wallet: Wallet) (next: Account) useInput =
    Contract.Requires(true)
    let target =
        if useInput then wallet
        else { Current = next; Original = next }
    target.Current <- next

[<ProveFails("returns false")>]
let borrowedWalletWrite () =
    let first = { Balance = 5; Tag = 0 }
    let wallet = { Current = first; Original = first }
    replaceCurrent wallet { Balance = 6; Tag = 0 } true
    obj.ReferenceEquals(wallet.Current, first)

// The caller can now reach the fresh account through two paths.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let install (wallet: Wallet) (account: Account) =
    Contract.Requires(true)
    wallet.Current <- account

[<MethodImpl(MethodImplOptions.NoInlining)>]
let publishCopy (wallet: Wallet) =
    Contract.Requires(true)
    let copy = freshAccount wallet.Original
    install wallet copy
    copy

[<Prove>]
let publishedIdentity (wallet: Wallet) =
    let previous = wallet.Current
    let original = wallet.Original
    let tag = original.Tag
    let copy = publishCopy wallet
    copy.Tag <- 7
    obj.ReferenceEquals(copy, wallet.Current) &&
    not (obj.ReferenceEquals(previous, copy)) &&
    obj.ReferenceEquals(wallet.Original, original) &&
    wallet.Current.Tag = 7 && original.Tag = tag

[<ProveFails("returns false")>]
let publishedIsShared () =
    let source = { Balance = 0; Tag = 0 }
    let wallet = { Current = source; Original = source }
    let copy = publishCopy wallet
    copy.Tag <- 7
    wallet.Current.Tag <> 7

[<Prove>]
let installLocal (wallet: Wallet) =
    let local = { Balance = 0; Tag = 3 }
    install wallet local
    wallet.Current.Tag <- 4
    local.Tag = 4 && obj.ReferenceEquals(local, wallet.Current)

// The same install call only initializes a local wallet here.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let buildLocal (source: Account) =
    Contract.Requires(true)
    let wallet = { Current = source; Original = source }
    install wallet (freshAccount source)
    wallet

[<Prove>]
let escapeThroughResult (source: Account) =
    let wallet = buildLocal source
    let before = source.Tag
    wallet.Current.Tag <- 7
    obj.ReferenceEquals(wallet.Original, source) &&
    not (obj.ReferenceEquals(wallet.Current, source)) && source.Tag = before

[<MethodImpl(MethodImplOptions.NoInlining)>]
let refresh (wallet: Wallet) =
    Contract.Requires(true)
    install wallet (freshAccount wallet.Original)

[<Prove>]
let publishedTwice (wallet: Wallet) =
    refresh wallet
    let first = wallet.Current
    first.Tag <- 5
    refresh wallet
    wallet.Current.Tag <- 6
    first.Tag = 5 && not (obj.ReferenceEquals(first, wallet.Current))

// A fresh account escapes only if the caller's wallet receives it.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let installIf (wallet: Wallet) (next: Account) enabled =
    Contract.Requires(true)
    if enabled then install wallet next

[<MethodImpl(MethodImplOptions.NoInlining)>]
let offerCopy (wallet: Wallet) enabled =
    Contract.Requires(true)
    let copy = freshAccount wallet.Original
    installIf wallet copy enabled
    copy

[<Prove>]
let conditionalEscape (wallet: Wallet) enabled =
    let old = wallet.Current
    let before = old.Tag
    let copy = offerCopy wallet enabled
    copy.Tag <- before + 1
    obj.ReferenceEquals(wallet.Current, copy) = enabled &&
    obj.ReferenceEquals(wallet.Current, old) = not enabled &&
    wallet.Current.Tag = (if enabled then before + 1 else before) &&
    old.Tag = before

[<ProveFails("returns false")>]
let conditionalShared () =
    let source = { Balance = 0; Tag = 0 }
    let wallet = { Current = source; Original = source }
    let copy = offerCopy wallet true
    wallet.Current.Tag <- 7
    copy.Tag <> 7

[<ProveFails("returns false")>]
let conditionalPrivate () =
    let source = { Balance = 0; Tag = 0 }
    let wallet = { Current = source; Original = source }
    let copy = offerCopy wallet false
    obj.ReferenceEquals(wallet.Current, copy)

[<MethodImpl(MethodImplOptions.NoInlining)>]
let buildConditional (source: Account) enabled =
    Contract.Requires(true)
    let wallet = { Current = source; Original = source }
    installIf wallet (freshAccount source) enabled
    wallet

[<Prove>]
let conditionalLocal (source: Account) enabled =
    let wallet = buildConditional source enabled
    obj.ReferenceEquals(wallet.Current, source) = not enabled &&
    obj.ReferenceEquals(wallet.Original, source)

// A read between two writes must capture the intermediate account.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let replaceTwice (wallet: Wallet) (next: Account) replace =
    Contract.Requires(true)
    install wallet (freshAccount wallet.Original)
    let saved = wallet.Current
    installIf wallet next replace
    saved

[<Prove>]
let linksBetweenWrites (wallet: Wallet) (next: Account) replace =
    let old = wallet.Current
    let saved = replaceTwice wallet next replace
    let before = next.Tag
    saved.Tag <- before + 1
    not (obj.ReferenceEquals(old, saved)) &&
    obj.ReferenceEquals(wallet.Current, if replace then next else saved) &&
    wallet.Current.Tag = (if replace then before else before + 1) &&
    next.Tag = before

[<ProveFails("returns false")>]
let linksOverwritten () =
    let source = { Balance = 0; Tag = 0 }
    let wallet = { Current = source; Original = source }
    let saved = replaceTwice wallet source true
    obj.ReferenceEquals(wallet.Current, saved)

type Duo = { mutable First: Account; mutable Second: Account }

[<MethodImpl(MethodImplOptions.NoInlining)>]
let swap (duo: Duo) =
    Contract.Requires(true)
    let saved = duo.First
    duo.First <- duo.Second
    duo.Second <- saved

[<Prove>]
let swapLinks (duo: Duo) =
    let first, second = duo.First, duo.Second
    swap duo
    obj.ReferenceEquals(duo.First, second) && obj.ReferenceEquals(duo.Second, first)

[<MethodImpl(MethodImplOptions.NoInlining)>]
let swapOrShare (duo: Duo) exchange =
    Contract.Requires(true)
    if exchange then swap duo
    else duo.Second <- duo.First
    duo.First

[<Prove>]
let linksAfterBranch (duo: Duo) exchange =
    let first, second = duo.First, duo.Second
    let result = swapOrShare duo exchange
    obj.ReferenceEquals(duo.First, result) &&
    obj.ReferenceEquals(duo.Second, first) &&
    obj.ReferenceEquals(result, if exchange then second else first)

[<ProveFails("returns false")>]
let linksShared () =
    let duo = { First = { Balance = 0; Tag = 0 }; Second = { Balance = 1; Tag = 1 } }
    let result = swapOrShare duo false
    result.Tag <- 7
    duo.Second.Tag = 1

// The old child receives the tag write. The balance write follows
// the conditional replacement, so its target depends on both inputs.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let postReplacement (wallet: Wallet) (next: Account) replace =
    Contract.Ensures(wallet.Current.Balance = 7)
    let old = wallet.Current
    old.Tag <- 9
    installIf wallet next replace
    wallet.Current.Balance <- 7
    old

[<Prove>]
let mixedTargets (wallet: Wallet) (next: Account) replace =
    let old = wallet.Current
    let balance = old.Balance
    let nextBalance = next.Balance
    let nextTag = next.Tag
    let saved = postReplacement wallet next replace
    obj.ReferenceEquals(old, saved) &&
    obj.ReferenceEquals(wallet.Current, if replace then next else old) &&
    wallet.Current.Balance = 7 &&
    (obj.ReferenceEquals(old, next) ||
        (next.Tag = nextTag && (if replace then old.Balance = balance else next.Balance = nextBalance)))

[<ProveFails("returns false")>]
let mixedShared () =
    let account = { Balance = 1; Tag = 0 }
    let wallet = { Current = account; Original = account }
    postReplacement wallet account true |> ignore
    account.Balance = 1

[<ProveFails("returns false")>]
let mixedSavedChild () =
    let account = { Balance = 1; Tag = 0 }
    let wallet = { Current = account; Original = account }
    let saved = postReplacement wallet { Balance = 2; Tag = 0 } true
    saved.Tag = 0
