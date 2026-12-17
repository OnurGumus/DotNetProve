module ListBoundaries

open System.Collections.Generic
open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

type Leaf = { Value: int }
type Box = { mutable Items: Leaf list }
type Wrapper = { Child: Leaf }

[<MethodImpl(MethodImplOptions.NoInlining)>]
let headPresent (items: Leaf list) =
    Contract.Requires(items.Length > 0)
    Contract.Ensures(Contract.Result<bool>())
    not (obj.ReferenceEquals(items.Head, null))

[<Prove>]
let validHead () = headPresent [{ Value = 1 }]

[<ProveFails("passes a list with a null element")>]
let nullHead () = headPresent [Unchecked.defaultof<Leaf>]

[<ProveFails("passes a list with a null element")>]
let nullTail () = headPresent [{ Value = 1 }; Unchecked.defaultof<Leaf>]

[<MethodImpl(MethodImplOptions.NoInlining)>]
let fieldHeadPresent (box: Box) =
    Contract.Requires(box.Items.Length > 0)
    Contract.Ensures(Contract.Result<bool>())
    not (obj.ReferenceEquals(box.Items.Head, null))

[<Prove>]
let validField () = fieldHeadPresent { Items = [{ Value = 2 }] }

[<ProveFails("stores a list with a null element")>]
let nullField () = fieldHeadPresent { Items = [Unchecked.defaultof<Leaf>] }

[<ProveFails("stores a list with a null element")>]
let replaceField (box: Box) =
    box.Items <- [Unchecked.defaultof<Leaf>]
    fieldHeadPresent box

[<Pure; MethodImpl(MethodImplOptions.NoInlining)>]
let wrap (leaf: Leaf) =
    Contract.Ensures(Contract.Result<Wrapper list>().Length = 1)
    [{ Child = leaf }]

[<Prove>]
let wrappedLength () = (wrap { Value = 1 }).Length = 1

[<ProveFails("skipped: a contracted list result with reference fields")>]
let sharedChild () =
    let leaf = { Value = 1 }
    let x = (wrap leaf).Head
    obj.ReferenceEquals(x, null) || not (obj.ReferenceEquals(x.Child, leaf))

[<MustThrow(typeof<KeyNotFoundException>)>]
let findEmptyThrows () =
    List.find (fun (x: Leaf) -> x.Value > 0) [] |> ignore

[<Throws(typeof<KeyNotFoundException>)>]
let findMayMiss (xs: Leaf list) =
    List.find (fun x -> x.Value > 0) xs |> ignore

[<Prove>]
let catchMiss () =
    try
        List.find (fun (x: Leaf) -> x.Value > 0) [] |> ignore
        false
    with :? KeyNotFoundException -> true

[<MustThrow(typeof<System.NullReferenceException>)>]
let findNullThrows () =
    List.find (fun (x: Leaf) -> x.Value > 0) [Unchecked.defaultof<Leaf>] |> ignore

[<Prove>]
let catchNullPredicate () =
    try
        List.find (fun (x: Leaf) -> x.Value > 0) [Unchecked.defaultof<Leaf>] |> ignore
        false
    with :? System.NullReferenceException -> true

[<Prove>]
let findStopsBeforeNull () =
    let items = [{ Value = 1 }; Unchecked.defaultof<Leaf>]
    (List.find (fun x -> x.Value > 0) items).Value = 1

type Buffer = { mutable Items: int list }

[<Prove>]
let repeatedStores (b: Buffer) =
    Prove.Assume(b.Items.Length <= System.Int32.MaxValue - 14)
    let before = b.Items
    b.Items <- 1 :: b.Items
    b.Items <- 2 :: b.Items
    b.Items <- 3 :: b.Items
    b.Items <- 4 :: b.Items
    b.Items <- 5 :: b.Items
    b.Items <- 6 :: b.Items
    b.Items <- 7 :: b.Items
    b.Items <- 8 :: b.Items
    b.Items <- 9 :: b.Items
    b.Items <- 10 :: b.Items
    b.Items <- 11 :: b.Items
    b.Items <- 12 :: b.Items
    b.Items <- 13 :: b.Items
    b.Items <- 14 :: b.Items
    b.Items.Head = 14 && (before.IsEmpty || b.Items.[14] = before.Head)

[<Prove>]
let optionalStores (b: Buffer) flags =
    Prove.Assume(b.Items.Length = 1)
    let last = b.Items.Head
    if flags &&& 1 <> 0 then b.Items <- 1 :: b.Items
    if flags &&& 2 <> 0 then b.Items <- 2 :: b.Items
    if flags &&& 4 <> 0 then b.Items <- 3 :: b.Items
    if flags &&& 8 <> 0 then b.Items <- 4 :: b.Items
    if flags &&& 16 <> 0 then b.Items <- 5 :: b.Items
    if flags &&& 32 <> 0 then b.Items <- 6 :: b.Items
    b.Items.[b.Items.Length - 1] = last &&
        (if flags &&& 32 <> 0 then b.Items.Head = 6 else true)
