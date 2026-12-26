module Grouping
open System

[<Struct>]
type Size = { X: int64; Y: int64; Z: int64 }

[<Prove>]
let readRow (rows: Size list[]) t =
    Prove.Assume(t >= 0 && t < rows.Length)
    let row = rows[t]
    Prove.Assume(not (isNull (box row)) && row.Length > 0)
    row.Head.X = rows[t].Head.X

[<Prove>]
let writeRow (rows: Size list[]) (i: int) (x: int64) =
    Prove.Assume(i >= 0 && i < rows.Length)
    rows[i] <- [{ X = x; Y = 4L; Z = 1L }]
    rows[i].Length = 1 && rows[i].Head.X = x

[<Prove; ProveFails("returns false")>]
let aliasedListArrays (a: int list[]) (b: int list[]) =
    Prove.Assume(a.Length = 1 && b.Length = 1)
    a[0] <- [1]
    b[0] <- [2]
    a[0].Head = 1

[<Prove>]
let emptyListSlot () =
    let a = Array.zeroCreate<int list> 2
    a[0] <- []
    isNull (box a[1]) && not (isNull (box a[0])) && a[0].IsEmpty

[<Prove>]
let copyKeepsSource (a: int[]) i =
    Prove.Assume(i >= 0 && i < a.Length)
    let before = a[i]
    let b = Array.copy a
    let v = b[i]
    b[i] <- 0
    before = v && a[i] = before && b[i] = 0 && b.Length = a.Length

[<Prove>]
let repeatedKeys a b =
    let gs = [a; b; a] |> List.groupBy (fun (x: int) -> x)
    let key, members = gs.Head
    key = a && gs.Length = (if a = b then 1 else 2) &&
        members.Length = (if a = b then 3 else 2) && members[1] = a

[<Prove; ProveFails("returns false")>]
let wrongCount (a: int) b = ([a; b] |> List.groupBy (fun n -> n)).Length = 2

[<Prove>]
let boundedGroups (xs: int list) =
    Prove.Assume(xs.Length <= 3)
    let gs = xs |> List.groupBy (fun n -> n &&& 1)
    gs.Length <= 2 && gs.Length <= xs.Length && gs.IsEmpty = xs.IsEmpty

[<Prove>]
let tupleKey (a: Size) (b: Size) (flag: bool) =
    let gs = [a; b] |> List.groupBy (fun size -> size, 1, flag, false, true, false) |> List.map snd
    gs.Length = (if a = b then 1 else 2) && gs.Head.Head.X = a.X

[<Prove>]
let groupOrder a b =
    let gs = [a; b; a + 2] |> List.groupBy (fun n -> n &&& 1)
    let k, xs = gs.Head
    k = (a &&& 1) && xs.Head = a && xs[xs.Length - 1] = a + 2 &&
        (gs.Length = 1 || (snd gs[1]).Head = b)

[<Prove; ProveFails("returns false")>]
let copiedWrong () =
    let a = [|1|]
    let c = Array.copy a
    c[0] <- 0
    a[0] = 0

[<Prove; ProveFails("divides by zero")>]
let shortUnsafe () =
    let gs = [4; 0] |> List.groupBy (fun n -> 20 / n)
    gs.Length > 0

[<Prove; ProveFails("skipped: List.groupBy needs a proven length of at most 8")>]
let noTruncation (xs: int list) =
    (xs |> List.groupBy (fun x -> x)).Length <= 8

[<Prove; ProveFails("returns false")>]
let rowWrong () =
    let rows = Array.zeroCreate<Size list> 1
    rows[0] <- [{ X = 4L; Y = 0L; Z = 0L }]
    rows[0].Head.X = 3L

[<Prove; ProveFails("skipped: comparing collection or option references")>]
let sameIdentity (a: int list) (b: int list) =
    Object.ReferenceEquals(a, b)

[<Prove>]
let keepOther (rows: int list[]) i j =
    Prove.Assume(i >= 0 && i < rows.Length && j >= 0 && j < rows.Length && i <> j)
    let old = rows[i]
    Prove.Assume(not (isNull (box old)) && old.Length > 0)
    rows[j] <- [7]
    rows[i].Length = old.Length && rows[i].Head = old.Head

[<Prove>]
let emptyGroups () =
    let grouped = List.groupBy (fun x -> 1 / x) []
    grouped.IsEmpty

[<Prove>]
let singleEvaluation () =
    let calls = [|0|]
    let groups =
        [2; 1; 2] |> List.groupBy (fun x ->
            calls[0] <- calls[0] + 1
            x)
    groups.Length = 2 && calls[0] = 3

[<MustThrow(typeof<ArgumentNullException>)>]
let copyNull () = Array.copy Unchecked.defaultof<int[]>

[<Prove>]
let eightValues () =
    let groups = [0; 1; 2; 3; 4; 5; 6; 7] |> List.groupBy (fun i -> i % 2)
    groups.Length = 2 && (snd groups[1])[3] = 7

[<Prove; ProveFails("skipped: List.groupBy needs a proven length of at most 8")>]
let ninthValue () =
    let groups = [0; 1; 2; 3; 4; 5; 6; 7; 8] |> List.groupBy (fun i -> i)
    groups.Length = 8

[<Struct; CustomEquality; NoComparison>]
type ModKey =
    { Value: int }
    override k.Equals o =
        match o with
        | :? ModKey as b -> k.Value % 2 = b.Value % 2
        | _ -> false
    override k.GetHashCode() = k.Value % 2

[<Prove; ProveFails("skipped: List.groupBy key of type")>]
let customKey () =
    ([1; 3] |> List.groupBy (fun i -> { Value = i })).Length = 2

[<Prove>]
let copiedStruct (v: Size) =
    let a = [| v |]
    let b = Array.copy a
    b[0] <- { v with X = 0L }
    b[0].X = 0L && a[0].X = v.X && b[0].Y = v.Y

[<Prove>]
let filteredGroups (a: int) =
    let calls = [|0|]
    let gs =
        [a; 1; 2] |> List.filter (fun n -> n <> 0)
        |> List.groupBy (fun x ->
            calls[0] <- calls[0] + 1
            6 / x)
    calls[0] = (if a = 0 then 2 else 3) && gs.Length >= 2

[<Prove; ProveFails("returns false")>]
let nullableArray (rows: int list[] | null) =
    not (isNull rows)

[<Prove>]
let narrowKey (a: byte) (b: byte) =
    let groups = [a; b] |> List.groupBy (fun x -> x)
    groups.Length = (if a = b then 1 else 2)
