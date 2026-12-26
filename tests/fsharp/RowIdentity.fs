module RowIdentity

open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

type Part = { Key: int; Serial: int }

[<Pure; NoThrow; MethodImpl(MethodImplOptions.NoInlining)>]
let buckets (xs: Part list) =
    Contract.Ensures(Contract.Result<Part list list>().Length <= xs.Length)
    Contract.Ensures(Contract.ForAll(0, Contract.Result<Part list list>().Length, fun i ->
        let row = Contract.Result<Part list list>().[i]
        row.Length > 0 && row.Length <= xs.Length))
    xs |> List.groupBy (fun x -> x.Key) |> List.map snd

[<Prove>]
let sameCell (xs: Part list) (i: int) (j: int) =
    let rows = buckets xs
    if i < 0 || i >= rows.Length || j < 0 || j >= rows[i].Length then true else
    let row = rows[i]
    obj.ReferenceEquals(row[j], rows[i][j])

[<Prove; ProveFails("skipped: contracted row identity inconclusive")>]
let wrongRow (xs: Part list) =
    let rows = buckets xs
    rows.Length < 2 || obj.ReferenceEquals(rows[0][0], rows[1][0])

[<Prove; ProveFails("skipped: contracted row identity inconclusive")>]
let wrongColumn (xs: Part list) =
    let rows = buckets xs
    rows.IsEmpty || rows.Head.Length < 2 || obj.ReferenceEquals(rows.Head[0], rows.Head[1])

[<Prove; ProveFails("skipped: contracted row identity inconclusive")>]
let wrongCall (xs: Part list) (ys: Part list) =
    let a = buckets xs
    let b = buckets ys
    a.IsEmpty || b.IsEmpty || obj.ReferenceEquals(a.Head.Head, b.Head.Head)

[<Prove; ProveFails("skipped: only reference identity")>]
let fields (xs: Part list) =
    let rows = buckets xs
    rows.IsEmpty || rows.Head.Head.Key = 0

[<Prove; ProveFails("skipped: contracted row identity inconclusive")>]
let sharedCell (xs: Part list) =
    let rows = buckets xs
    rows.IsEmpty || rows.Head.Length < 2 || not (obj.ReferenceEquals(rows.Head[0], rows.Head[1]))

[<Prove>]
let selected (xs: Part list) (i: int) (j: int) =
    let rows = buckets xs
    if i < 0 || i >= rows.Length || j < 0 || j >= rows[i].Length then true else
    let value = rows[i][j]
    obj.ReferenceEquals(value, rows[i][j])

[<Prove; ProveFails("indexes a list out of range")>]
let beyond (a: Part) =
    let rows = buckets [a]
    rows.IsEmpty || obj.ReferenceEquals(rows.Head[rows.Head.Length], rows.Head.Head)

[<Pure; NoThrow; MethodImpl(MethodImplOptions.NoInlining)>]
let singleton (a: Part) =
    Contract.Ensures(Contract.Result<Part list list>().Length = 1)
    Contract.Ensures(Contract.Result<Part list list>().Head.Length = 1)
    Contract.Ensures(obj.ReferenceEquals(Contract.Result<Part list list>().Head.Head, a))
    [[a]]

[<Prove>]
let returned (a: Part) =
    obj.ReferenceEquals((singleton a).[0].[0], a)

[<Pure; NoThrow; ProveFails("breaks its Ensures"); MethodImpl(MethodImplOptions.NoInlining)>]
let replaces (a: Part) (b: Part) =
    Contract.Ensures(obj.ReferenceEquals(Contract.Result<Part list list>().Head.Head, a))
    [[b]]

[<Prove; ProveFails("relies on the contract")>]
let invalidDependency (a: Part) (b: Part) =
    obj.ReferenceEquals((replaces a b).Head.Head, a)

type Holder = { mutable Value: Part }

[<Prove; ProveFails("skipped: only reference identity")>]
let cannotStore (xs: Part list) (target: Holder) =
    let rows = buckets xs
    if rows.IsEmpty then true else
    target.Value <- rows.Head.Head
    target.Value.Key = 0
