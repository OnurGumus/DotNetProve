module RecordFind

open Effects
open MutableLists
open FieldFilters

[<Prove>]
let findTryAt (accounts: Account list) minimum =
    match List.tryFind (fun a -> a.Tag > minimum) accounts with
    | Some a -> a.Tag > minimum
    | None -> not (List.exists (fun a -> a.Tag > minimum) accounts)

[<Prove>]
let findGuarded (portfolio: Portfolio) minimum =
    let accounts = portfolio.Accounts
    if List.exists (fun a -> a.Tag > minimum) accounts then
        let found = List.find (fun a -> a.Tag > minimum) accounts
        found.Tag > minimum
    else true

[<Prove>]
let findFirst (accounts: Account list) =
    Prove.Assume(accounts.Length >= 3 && accounts.[0].Tag = 0 &&
                 accounts.[1].Tag = 1 && accounts.[2].Tag = 1)
    let first = List.find (fun a -> a.Tag = 1) accounts
    obj.ReferenceEquals(first, accounts.[1])

[<Prove>]
let findSame (accounts: Account list) minimum =
    match List.tryFind (fun a -> a.Tag > minimum) accounts with
    | None -> true
    | Some a -> obj.ReferenceEquals(a, List.find (fun b -> b.Tag > minimum) accounts)

[<Prove>]
let findEmpty (accounts: Account list) =
    Prove.Assume(accounts.IsEmpty)
    List.tryFind (fun a -> a.Tag > 0) accounts |> Option.isNone

[<ProveFails("List.find has no matching element")>]
let findMissing (accounts: Account list) =
    Prove.Assume(accounts.Length = 1 && accounts.Head.Tag = 0 && accounts.Head.Balance = 0)
    List.find (fun a -> a.Tag > 0) accounts |> ignore
    true

// The source is first indexed after the search. An earlier match
// still takes precedence over every later position.
[<Prove>]
let findLateRead (accounts: Account list) =
    let saved = List.tryFind (fun a -> a.Tag > 0) accounts
    if accounts.IsEmpty || accounts.Head.Tag <= 0 then true
    else
        match saved with
        | Some a -> obj.ReferenceEquals(a, accounts.Head)
        | None -> false

[<Prove>]
let findWrite (portfolio: Portfolio) =
    Prove.Assume(portfolio.Accounts.Length > 0 && portfolio.Accounts.Head.Tag = 1)
    let selected = List.find (fun a -> a.Tag = 1) portfolio.Accounts
    selected.Tag <- 0
    portfolio.Accounts.Head.Tag = 0 && obj.ReferenceEquals(portfolio.Accounts.Head, selected)

[<Prove>]
let findAgain (accounts: Account list) =
    Prove.Assume(accounts.Length = 2 && accounts.Head.Tag = 1 && accounts.[1].Tag = 1)
    let saved = List.tryFind (fun a -> a.Tag = 1) accounts
    accounts.Head.Tag <- 0
    let next = List.tryFind (fun a -> a.Tag = 1) accounts
    match saved with
    | None -> false
    | Some original ->
        original.Tag = 0 &&
        match next with
        | None -> obj.ReferenceEquals(original, accounts.[1])
        | Some a -> obj.ReferenceEquals(a, accounts.[1]) && not (obj.ReferenceEquals(a, original))

[<Prove>]
let findFiltered (accounts: Account list) =
    let kept = List.filter (fun a -> a.Tag > 0) accounts
    if kept.IsEmpty then true
    else
        let found = List.find (fun a -> a.Tag > 0) kept
        obj.ReferenceEquals(found, kept.Head)

[<Prove>]
let findFilterHead (accounts: Account list) minimum =
    let kept = List.filter (fun a -> a.Balance >= minimum) accounts
    match List.tryFind (fun a -> a.Balance >= minimum) accounts with
    | Some a -> not kept.IsEmpty && obj.ReferenceEquals(a, kept.Head)
    | None -> kept.IsEmpty

[<Prove>]
let findBranch (book: Book) clear =
    Prove.Assume(book.Current.Length > 0 && book.Current.Head.Tag = 1 && book.Archive.IsEmpty)
    let saved = List.find (fun a -> a.Tag > 0) book.Current
    if clear then book.Current <- book.Archive
    match List.tryFind (fun a -> a.Tag > 0) book.Current with
    | Some a -> not clear && obj.ReferenceEquals(a, saved)
    | None -> clear

[<Prove>]
let findConstant (accounts: Account list) keep =
    match List.tryFind (fun _ -> keep) accounts with
    | None -> accounts.IsEmpty || not keep
    | Some a -> keep && not accounts.IsEmpty && obj.ReferenceEquals(a, accounts.Head)

[<ProveFails("returns false")>]
let findLastInstead (accounts: Account list) =
    Prove.Assume(accounts.Length = 2 && accounts.Head.Tag = 1 && accounts.[1].Tag = 1 &&
                 accounts.Head.Balance = 0 && accounts.[1].Balance = 2)
    let found = List.find (fun x -> x.Tag = 1) accounts
    obj.ReferenceEquals(found, accounts.[1])

[<ProveFails("returns false")>]
let findShared (portfolio: Portfolio) (other: Account) =
    Prove.Assume(portfolio.Accounts.Length = 1 && other.Tag = 1 && other.Balance = 0 &&
                 obj.ReferenceEquals(other, portfolio.Accounts.Head))
    let saved = List.tryFind (fun x -> x.Tag = 1) portfolio.Accounts
    other.Tag <- 0
    match saved with
    | Some a -> a.Tag = 1
    | None -> true

[<ProveFails("List.find has no matching element")>]
let findAfterWrite (accounts: Account list) =
    Prove.Assume(accounts.Length = 1 && accounts.Head.Tag = 1 && accounts.Head.Balance = 0)
    let found = List.find (fun a -> a.Tag > 0) accounts
    found.Tag <- 0
    List.find (fun a -> a.Tag > 0) accounts |> ignore
    true

[<ProveFails("skipped: an unsupported F# record list predicate")>]
let findMayThrow (accounts: Account list) =
    List.tryFind (fun a -> 1 / a.Tag > 0) accounts |> Option.isSome

[<ProveFails("skipped: a collection predicate that writes memory")>]
let findWrites (accounts: Account list) =
    List.find (fun a -> a.Tag <- 1; a.Tag > 0) accounts |> ignore
    true

[<Prove>]
let findLiteral () =
    let a = { Tag = 1; Balance = 0 }
    let b = { Tag = 1; Balance = 2 }
    let first = List.find (fun x -> x.Tag = 1) [a; b; a]
    first.Balance <- 42
    a.Balance = 42 && b.Balance = 2

[<Prove>]
let findLocalFilter (a: Account) (b: Account) =
    let kept = [a; b] |> List.filter (fun x -> x.Tag > 0)
    match List.tryFind (fun x -> x.Balance > 0) kept with
    | None -> (a.Tag <= 0 || a.Balance <= 0) && (b.Tag <= 0 || b.Balance <= 0)
    | Some x ->
        if a.Tag > 0 && a.Balance > 0 then obj.ReferenceEquals(x, a)
        else obj.ReferenceEquals(x, b)

[<ProveFails("List.find has no matching element")>]
let findLiteralEmpty () =
    List.find (fun (x: Account) -> x.Tag > 0) [] |> ignore
    true

[<ProveFails("skipped: a record search without known non-null list elements")>]
let findNullable (accounts: (Account | null) list) keep =
    List.tryFind (fun _ -> keep) accounts |> Option.isSome

// Release can remove the predicate branch and keep only one exit.
[<Prove>]
let findAlways (accounts: Account list) =
    Prove.Assume(not accounts.IsEmpty)
    obj.ReferenceEquals(List.find (fun _ -> true) accounts, accounts.Head)

[<ProveFails("List.find has no matching element")>]
let findNever (accounts: Account list) =
    Prove.Assume(accounts.Length = 1)
    List.find (fun _ -> false) accounts |> ignore
    true
