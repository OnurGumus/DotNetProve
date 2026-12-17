module ListOwnership

open Effects
open Ownership

[<Prove>]
let mappedBorrow (a: Account) (b: Account) first =
    let chosen = if first then a else b
    let result = [a; b] |> List.map (fun item -> if first then item else chosen)
    result.Head.Tag <- 7
    obj.ReferenceEquals(result.Head, chosen) && chosen.Tag = 7 &&
    obj.ReferenceEquals(result.[1], b)

[<Prove>]
let mappedCopies (a: Account) =
    let before = a.Balance
    let copies = [a; a] |> List.map freshAccount
    copies.Head.Balance <- before + 1
    a.Balance = before && copies.[1].Balance = before &&
    not (obj.ReferenceEquals(copies.Head, copies.[1]))

[<ProveFails("returns false")>]
let mappedAlias () =
    let a = { Balance = 1; Tag = 0 }
    let result = [a; a] |> List.map id
    result.Head.Balance <- 7
    result.[1].Balance = 1

[<Prove>]
let filteredBorrow (a: Account) (b: Account) =
    let keepA = a.Tag <> 0
    let keepB = b.Tag <> 0
    let selected = [a; b] |> List.filter (fun x -> x.Tag <> 0)
    a.Tag <- 0
    b.Tag <- 0
    if selected.IsEmpty then not keepA && not keepB
    else
        let first = if keepA then a else b
        selected.Head.Balance <- 7
        obj.ReferenceEquals(selected.Head, first) && first.Balance = 7 &&
        (selected.Length = 2) = (keepA && keepB)

[<ProveFails("returns false")>]
let filterShares () =
    let a = { Balance = 1; Tag = 1 }
    let selected = [a] |> List.filter (fun x -> x.Tag > 0)
    a.Balance <- 7
    selected.Head.Balance = 1

[<Prove>]
let capturedWrites (a: Account) (b: Account) =
    let before = a.Balance
    let results =
        [a; b] |> List.map (fun x ->
            a.Balance <- a.Balance + 1
            x.Balance <- x.Balance + 1
            a.Balance)
    results.Head = before + 2 &&
    results.[1] = before + (if obj.ReferenceEquals(a, b) then 4 else 3)

[<Prove>]
let filteredMap (a: Account) (b: Account) =
    let tagA, tagB = a.Tag, b.Tag
    let mutable count = 0
    let selected =
        [a; b]
        |> List.filter (fun x -> x.Tag > 0)
        |> List.map (fun x ->
            count <- count + 1
            x.Tag <- 0
            x)
    count = (if tagA > 0 then 1 else 0) + (if tagB > 0 then 1 else 0) &&
    count = selected.Length &&
    (count = 0 || obj.ReferenceEquals(selected.Head, (if tagA > 0 then a else b)))

[<Prove>]
let filterEffects (a: Account) =
    let before = a.Tag
    let selected =
        [a; a] |> List.filter (fun x ->
            x.Tag <- x.Tag + 1
            x.Tag = before + 2)
    a.Tag = before + 2 && selected.Length = 1 && obj.ReferenceEquals(selected.Head, a)

[<ProveFails("returns false")>]
let capturedAlias () =
    let a = { Balance = 1; Tag = 0 }
    let _ = [a; a] |> List.map (fun x -> a.Tag <- x.Tag + 1; x)
    a.Tag = 1

[<Prove>]
let emptyMap (a: Account) =
    let before = a.Tag
    let result = ([]: Account list) |> List.map (fun x -> a.Tag <- 7; x)
    result.IsEmpty && a.Tag = before

// Filter membership is fixed before map starts. The second callback
// still runs when a and b alias and the first callback clears the tag.
[<Prove>]
let keptOrder (a: Account) (b: Account) (c: Account) =
    let tagA, tagB, tagC = a.Tag, b.Tag, c.Tag
    let expected = (if tagA > 0 then 1 else 0) + (if tagB > 0 then 1 else 0) + (if tagC > 0 then 1 else 0)
    let selected = [a; b; c] |> List.filter (fun x -> x.Tag > 0)
    let mutable visited = 0
    let numbers = selected |> List.map (fun x ->
        visited <- visited + 1
        x.Tag <- 0
        visited)
    numbers.Length = visited && visited = expected && selected.Length = expected &&
    (numbers.Length < 2 || numbers.[1] = 2) &&
    (selected.Length < 2 || obj.ReferenceEquals(selected.[1], (if tagA > 0 && tagB > 0 then b else c))) &&
    a.Tag = (if tagA > 0 then 0 else tagA) &&
    b.Tag = (if tagB > 0 then 0 else tagB) &&
    c.Tag = (if tagC > 0 then 0 else tagC)

[<Prove>]
let guardedMap (a: Account) =
    let before = a.Tag
    let values = [a] |> List.filter (fun x -> x.Tag <> 0)
    let results = values |> List.map (fun x ->
        let n = 1 / x.Tag
        x.Tag <- 7
        n)
    results.IsEmpty = (before = 0) && a.Tag = (if before = 0 then 0 else 7)

[<ProveFails("overflows (checked conversion)")>]
let eagerCallback () =
    [0; 256] |> List.map (fun n -> Checked.byte n) |> ignore
    true

[<ProveFails("takes the head of an empty list")>]
let emptySelection () =
    let a = { Balance = 0; Tag = 1 }
    let selected = [a] |> List.filter (fun x -> x.Tag = 0)
    selected.Head.Tag = 0

[<Prove>]
let mutableCapture (a: Account) (b: Account) =
    let mutable selected = a
    let items = [b; a] |> List.map (fun x ->
        let previous = selected
        selected <- x
        previous)
    obj.ReferenceEquals(items.Head, a) && obj.ReferenceEquals(items.[1], b) &&
    obj.ReferenceEquals(selected, a)

// These proofs use symbolic lengths. The callback only forwards a value.
[<Prove>]
let identityAt (rates: Frames.Rate list) i =
    Prove.Assume(i >= 0 && i < rates.Length)
    let result = List.map id rates
    result.Length = rates.Length && obj.ReferenceEquals(result.[i], rates.[i])

[<Prove>]
let capturedAt (xs: int list) (a: Account) i =
    Prove.Assume(i >= 0 && i < xs.Length)
    let result = xs |> List.map (fun _ -> a)
    result.[i].Balance <- 7
    result.Length = xs.Length && a.Balance = 7 && obj.ReferenceEquals(result.Head, a)

[<ProveFails("returns false")>]
let capturedAtAlias (xs: int list) =
    if xs.Length < 2 then true
    else
        let a = { Balance = 1; Tag = 0 }
        let result = xs |> List.map (fun _ -> a)
        result.Head.Balance <- 7
        result.[1].Balance = 1

[<ProveFails("skipped: List.map requires a read-only element function")>]
let unknownVisits (xs: int list) (a: Account) =
    let tag = a.Tag
    xs |> List.map (fun _ -> a.Tag <- 7; a) |> ignore
    a.Tag = tag

[<System.Diagnostics.Contracts.Pure; ProveFails("violates [Pure]")>]
let impureMap (a: Account) =
    [a] |> List.map (fun x -> x.Tag <- 7; x) |> ignore
    true

[<NoAlloc; ProveFails("allocates: calls Microsoft.FSharp.Collections.ListModule::Map")>]
let mappedListAllocates (xs: int list) =
    (List.map id xs).Length = xs.Length
