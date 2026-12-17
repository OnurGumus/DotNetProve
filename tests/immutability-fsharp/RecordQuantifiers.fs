module RecordQuantifiers

open Effects
open MutableLists
open FieldFilters

[<Prove>]
let recordAllAt (accounts: Account list) minimum i =
    let all = List.forall (fun x -> x.Tag >= minimum) accounts
    if all && 0 <= i && i < accounts.Length then accounts.[i].Tag >= minimum
    else true

[<Prove>]
let recordAnyAt (accounts: Account list) minimum i =
    Prove.Assume(0 <= i && i < accounts.Length && accounts.[i].Tag > minimum)
    List.exists (fun a -> a.Tag > minimum) accounts

[<Prove>]
let recordQuantDual (accounts: Account list) minimum =
    List.forall (fun x -> x.Tag >= minimum) accounts =
        not (List.exists (fun x -> x.Tag < minimum) accounts)

[<Prove>]
let recordQuantEmpty (accounts: Account list) =
    Prove.Assume(accounts.IsEmpty)
    List.forall (fun a -> a.Tag > 0) accounts && not (List.exists (fun a -> a.Tag > 0) accounts)

[<Prove>]
let recordQuantConstant (accounts: Account list) active =
    (List.forall (fun _ -> active) accounts = (accounts.IsEmpty || active)) &&
    (List.exists (fun _ -> active) accounts = (not accounts.IsEmpty && active))

[<Prove>]
let recordQuantBool (holders: Holder list) =
    let all = List.forall (fun h -> h.Active) holders
    let some = List.exists (fun h -> h.Active) holders
    holders.IsEmpty || not all || some

[<Prove>]
let recordAllFiltered (portfolio: Portfolio) minimum =
    let kept = portfolio.Accounts |> List.filter (fun a -> a.Tag > minimum)
    kept |> List.forall (fun a -> a.Tag > minimum)

[<Prove>]
let recordAnyFiltered (accounts: Account list) =
    let kept = accounts |> List.filter (fun a -> a.Tag > 0)
    (List.exists (fun a -> a.Tag > 0) kept) = not kept.IsEmpty

[<Prove>]
let recordQuantWrite (portfolio: Portfolio) =
    Prove.Assume(portfolio.Accounts.Length = 1)
    let before = List.forall (fun a -> a.Tag > 0) portfolio.Accounts
    let first = portfolio.Accounts.Head
    let old = first.Tag
    first.Tag <- 0
    (before = (old > 0)) && not (List.exists (fun a -> a.Tag > 0) portfolio.Accounts)

[<Prove>]
let recordAnyBranch (book: Book) replace =
    Prove.Assume(book.Current.Length = 1 && book.Current.Head.Tag = 1 && book.Archive.IsEmpty)
    let saved = book.Current
    if replace then book.Current <- book.Archive
    (List.exists (fun a -> a.Tag = 1) book.Current = not replace) &&
    List.exists (fun a -> a.Tag = 1) saved

[<ProveFails("returns false")>]
let recordAllAlias (accounts: Account list) (other: Account) =
    Prove.Assume(accounts.Length = 1 && other.Tag = 1 && other.Balance = 0 &&
                 obj.ReferenceEquals(accounts.Head, other))
    let before = List.forall (fun a -> a.Tag > 0) accounts
    other.Tag <- 0
    before = List.forall (fun a -> a.Tag > 0) accounts

[<ProveFails("returns false")>]
let recordAnyAlias (portfolio: Portfolio) =
    Prove.Assume(portfolio.Accounts.Length = 2 && obj.ReferenceEquals(portfolio.Accounts.Head, portfolio.Accounts.[1]))
    Prove.Assume(portfolio.Accounts.Head.Tag = 1 && portfolio.Accounts.Head.Balance = 0)
    let kept = portfolio.Accounts |> List.filter (fun x -> x.Tag = 1)
    portfolio.Accounts.Head.Tag <- 0
    List.exists (fun x -> x.Tag = 1) kept

[<Prove>]
let recordAnySelection (accounts: Account list) minimum =
    let kept = List.filter (fun x -> x.Tag > minimum) accounts
    List.exists (fun x -> x.Tag > minimum) accounts = not kept.IsEmpty

[<Prove>]
let recordQuantFields (accounts: Account list) =
    List.forall (fun x -> x.Balance <= x.Tag) accounts =
        not (List.exists (fun x -> x.Balance > x.Tag) accounts)

[<ProveFails("returns false")>]
let recordAllWitness (accounts: Account list) =
    Prove.Assume(accounts.Length = 1)
    List.forall (fun a -> a.Tag <> 0) accounts

[<ProveFails("returns false")>]
let recordAnyEmpty (accounts: Account list) =
    Prove.Assume(accounts.IsEmpty)
    List.exists (fun a -> a.Tag >= 0) accounts

[<ProveFails("skipped: an unsupported F# record list predicate")>]
let recordAllMayThrow (accounts: Account list) =
    List.forall (fun a -> 1 / a.Tag > 0) accounts

[<Prove>]
let recordAllBeforeWrite (accounts: Account list) i =
    Prove.Assume(0 <= i && i < accounts.Length)
    let before = List.forall (fun x -> x.Tag > 0) accounts
    let original = accounts.[i].Tag
    accounts.[i].Tag <- 0
    (not before || original > 0) && not (List.forall (fun x -> x.Tag > 0) accounts)

[<Prove>]
let recordAnyBeforeFilter (accounts: Account list) =
    let found = List.exists (fun a -> a.Tag = 0) accounts
    let kept = List.filter (fun a -> a.Tag = 0) accounts
    found = not kept.IsEmpty

[<ProveFails("returns false")>]
let recordAnyWitness (portfolio: Portfolio) =
    Prove.Assume(portfolio.Accounts.Length = 1)
    List.exists (fun a -> a.Balance <> -1) portfolio.Accounts

[<ProveFails("skipped: quantifying over F# lists of records")>]
let recordAllNullable (accounts: (Account | null) list) =
    List.forall (fun a -> not (isNull a)) accounts

[<ProveFails("skipped: a collection predicate that writes memory")>]
let recordAnyWrites (accounts: Account list) =
    List.exists (fun a -> a.Tag <- 0; a.Tag > 0) accounts
