module LongGroups
open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

[<Prove>]
let countBounds (xs: int list) =
    let gs = List.groupBy (fun n -> n) xs
    gs.Length <= xs.Length && gs.IsEmpty = xs.IsEmpty

[<Prove>]
let firstKey (xs: int list) =
    let gs = List.groupBy (fun n -> n) xs
    xs.IsEmpty || fst gs.Head = xs.Head

[<Prove>]
let groupMember (xs: int list) (i: int) (j: int) =
    let gs = List.groupBy (fun n -> n) xs
    if i < 0 || i >= gs.Length then true else
    let key, values = gs[i]
    values.Length > 0 && values.Length <= xs.Length &&
        (j < 0 || j >= values.Length || values[j] = key)

[<Prove>]
let keysDiffer (xs: int list) (i: int) (j: int) =
    let gs = List.groupBy (fun n -> n) xs
    i < 0 || j < 0 || i >= gs.Length || j >= gs.Length ||
        (fst gs[i] = fst gs[j]) = (i = j)

[<Struct>]
type Size = { X: int64; Y: int64; Z: int64 }
type Part = { Size: Size; Weight: int; Flag: bool }

[<Prove>]
let sameFields (xs: Part list) (i: int) (j: int) =
    let gs = xs |> List.groupBy (fun p -> p.Size, p.Weight, p.Flag) |> List.map snd
    if i < 0 || i >= gs.Length then true else
    let members = gs[i]
    let a = members.Head
    if j < 0 || j >= members.Length then true else
    let b = members[j]
    a.Size.X = b.Size.X && a.Weight = b.Weight && a.Flag = b.Flag

[<Prove; ProveFails("returns false")>]
let wrongDistinctCount (xs: int list) =
    (List.groupBy (fun n -> n) xs).Length = xs.Length

[<Prove; ProveFails("skipped: List.groupBy needs a total key projection")>]
let unsafeKey (xs: int list) =
    (List.groupBy (fun n -> 10 / n) xs).Length <= xs.Length

[<Pure; NoThrow; MethodImpl(MethodImplOptions.NoInlining)>]
let partition (xs: int list) =
    Contract.Ensures(Contract.Result<int list list>().Length <= xs.Length)
    Contract.Ensures(Contract.Result<int list list>().IsEmpty = xs.IsEmpty)
    xs |> List.groupBy (fun x -> x) |> List.map snd

[<Prove>]
let partitionCount (xs: int list) =
    let result = partition xs
    result.Length <= xs.Length && result.IsEmpty = xs.IsEmpty

[<Prove; ProveFails("skipped: reading an inner list from a contracted result")>]
let partitionMember (xs: int list) =
    let result = partition xs
    result.IsEmpty || result.Head.Length > 0

[<Prove; ProveFails("skipped: List.groupBy needs a total key projection")>]
let effectfulKey (xs: int list) =
    let calls = [| 0 |]
    let groups = xs |> List.groupBy (fun x -> calls[0] <- 1; x)
    groups.IsEmpty || calls[0] = 0

[<Prove>]
let longInput (xs: int list) =
    Prove.Assume(xs.Length > 1000)
    let gs = List.groupBy (fun n -> n) xs
    gs.Length > 0 && (snd gs.Head).Head = xs.Head

[<Prove>]
let arbitraryKey (xs: Part list) (i: int) (j: int) =
    let groups = xs |> List.groupBy (fun p -> p.Weight)
    if i < 0 || i >= groups.Length then true else
    let key, group = groups[i]
    j < 0 || j >= group.Length || group[j].Weight = key


[<Prove; ProveFails("skipped: List.groupBy summary inconclusive")>]
let noInventedCounterexample (xs: bool list) =
    // The count summary alone allows three groups. No concrete input can.
    let gs = List.groupBy (fun n -> n) xs
    gs.Length <= 2

[<Prove>]
let groupHead (xs: Part list) =
    let groups = xs |> List.groupBy (fun p -> p.Weight) |> List.map snd
    xs.IsEmpty || System.Object.ReferenceEquals(groups.Head.Head, xs.Head)


type MutablePart = { mutable Code: int }

[<Prove>]
let keySnapshot (xs: MutablePart list) =
    if xs.IsEmpty then true else
    let before = xs.Head.Code
    let gs = xs |> List.groupBy (fun p -> p.Code)
    xs.Head.Code <- 7
    fst gs.Head = before && (snd gs.Head).Head.Code = 7

[<Prove; ProveFails("skipped: List.groupBy needs a total key projection")>]
let nullableInput (xs: (Part | null) list) =
    let groups = xs |> List.groupBy (fun p -> (Unchecked.nonNull p).Weight)
    groups.Length <= xs.Length

// A bound in the grouping model must not hide a failure in unrelated
// code. Ten items keep this out of the short counterexample search.
[<Prove; ProveFails("divides by zero")>]
let independentDivision (xs: int list) (d: int) =
    Prove.Assume(xs.Length = 10)
    let groups = List.groupBy (fun n -> n) xs
    10 / d = 0 || groups.Length <= xs.Length

[<Prove; ProveFails("skipped: List.groupBy summary inconclusive")>]
let impossibleThirdGroup (xs: bool list) =
    let groups = List.groupBy (fun n -> n) xs
    if groups.Length > 2 then 10 / (groups.Length - 3) = 0 else true

[<Prove; ProveFails("divides by zero")>]
let independentOfMember (xs: int list) (d: int) =
    Prove.Assume(xs.Length > 0)
    let groups = List.groupBy (fun n -> n) xs
    let key, values = groups.Head
    10 / d = 0 || values.Head = key
