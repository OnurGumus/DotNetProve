module RecordFilters

open Effects

[<Prove>]
let filterAt (accounts: Account list) minimum i =
    let retained = accounts |> List.filter (fun a -> a.Tag > minimum)
    Prove.Assume(0 <= i && i < retained.Length)
    retained.Length <= accounts.Length && retained.[i].Tag > minimum

[<Prove>]
let filterFirst (accounts: Account list) =
    Prove.Assume(not accounts.IsEmpty)
    let first = accounts.Head
    let selected = List.filter (fun a -> a.Tag <> 0) accounts
    if first.Tag = 0 then selected.IsEmpty || not (obj.ReferenceEquals(selected.Head, first))
    else not selected.IsEmpty && obj.ReferenceEquals(selected.Head, first)

[<Prove>]
let membershipSnapshot (accounts: Account list) i =
    Prove.Assume(0 <= i && i < accounts.Length)
    let original = accounts.[i]
    let accepted = original.Tag > 0
    let retained = accounts |> List.filter (fun a -> a.Tag > 0)
    original.Tag <- 7
    if accepted then not retained.IsEmpty
    else retained.IsEmpty || not (obj.ReferenceEquals(retained.Head, original))

[<Prove>]
let keptAlias (accounts: Account list) =
    Prove.Assume(accounts.Length > 0 && accounts.Head.Tag > 0)
    let kept = List.filter (fun a -> a.Tag > 0) accounts
    kept.Head.Tag <- 0
    accounts.Head.Tag = 0 && not kept.IsEmpty && obj.ReferenceEquals(accounts.Head, kept.Head)

[<ProveFails("returns false")>]
let filterIsNotACopy (accounts: Account list) =
    Prove.Assume(accounts.Length = 1 && accounts.Head.Tag = 1)
    let selected = List.filter (fun a -> a.Tag > 0) accounts
    accounts.Head.Tag <- 0
    selected.Head.Tag > 0

[<Prove>]
let filterExternal (accounts: Account list) (externalAccount: Account) i =
    let kept = accounts |> List.filter (fun a -> a.Balance >= 0)
    let before = externalAccount.Balance
    Prove.Assume(0 <= i && i < kept.Length)
    kept.[i].Balance <- -1
    externalAccount.Balance = (if obj.ReferenceEquals(externalAccount, kept.[i]) then -1 else before)

[<Prove>]
let filteredOrder (accounts: Account list) =
    Prove.Assume(accounts.Length = 3)
    let a,b,c = accounts.[0], accounts.[1], accounts.[2]
    Prove.Assume(a.Tag > 0 && b.Tag <= 0 && c.Tag > 0)
    let retained = List.filter (fun x -> x.Tag > 0) accounts
    retained.Length = 2 && obj.ReferenceEquals(retained.[0], a) && obj.ReferenceEquals(retained.[1], c)

[<Prove>]
let retainedBool (holders: Holder list) =
    let active = holders |> List.filter (fun h -> h.Active)
    active.IsEmpty || active.Head.Active

[<ProveFails("returns false")>]
let repeatedSurvivor (accounts: Account list) =
    Prove.Assume(accounts.Length = 2 && accounts.[0].Tag = 1 &&
                 obj.ReferenceEquals(accounts.[0], accounts.[1]))
    let kept = accounts |> List.filter (fun a -> a.Tag = 1)
    kept.[0].Balance <- 7
    kept.[1].Balance <> 7

[<ProveFails("takes the head of an empty list")>]
let filterCanBeEmpty (accounts: Account list) =
    Prove.Assume(accounts.Length = 1 && accounts.Head.Tag = 0)
    let kept = accounts |> List.filter (fun a -> a.Tag > 0)
    kept.Head.Tag > 0

[<ProveFails("skipped: a collection predicate that writes memory")>]
let filterWrites (accounts: Account list) =
    accounts |> List.filter (fun a -> a.Tag <- 0; true) |> ignore
    true

// The first source read occurs after selection. Both views still refer
// to the same object, but the next filter sees a different tag.
[<Prove>]
let filterAgain (accounts: Account list) =
    Prove.Assume(accounts.Length = 1)
    let before = accounts |> List.filter (fun x -> x.Tag > 0)
    let first = accounts.Head
    let old = first.Tag
    first.Tag <- 0
    let after = accounts |> List.filter (fun x -> x.Tag > 0)
    after.IsEmpty && (before.IsEmpty = (old <= 0)) &&
    (before.IsEmpty || before.Head.Tag = 0)

[<Prove>]
let filterTwice (accounts: Account list) i =
    let selected =
        accounts
        |> List.map id
        |> List.filter (fun x -> x.Tag <> 0)
        |> List.filter (fun x -> x.Balance > 0)
    if i >= 0 && i < selected.Length then
        let x = selected.[i]
        x.Tag <> 0 && x.Balance > 0 && selected.Length <= accounts.Length
    else true

[<Prove>]
let filterNoSource (accounts: Account list) =
    Prove.Assume(accounts.IsEmpty)
    (List.filter (fun a -> a.Tag > 0) accounts).IsEmpty

[<ProveFails("returns false")>]
let filteredExternalAlias (accounts: Account list) (other: Account) =
    Prove.Assume(accounts.Length = 1 && obj.ReferenceEquals(other, accounts.Head) && other.Tag = 1)
    let kept = List.filter (fun a -> a.Tag > 0) accounts
    other.Tag <- 0
    kept.Head.Tag = 1

[<ProveFails("skipped: quantifying over F# lists of records")>]
let filterMayThrow (accounts: Account list) =
    List.filter (fun x -> 1 / x.Tag > 0) accounts |> ignore
    true

[<ProveFails("skipped: quantifying over F# lists of records")>]
let filterNullable (accounts: (Account | null) list) =
    List.filter (fun x -> not (isNull x)) accounts |> ignore
    true

[<Prove>]
let filterConstant (accounts: Account list) keep =
    let selected = List.filter (fun _ -> keep) accounts
    selected.Length = (if keep then accounts.Length else 0) &&
    (selected.IsEmpty || obj.ReferenceEquals(selected.Head, accounts.Head))
