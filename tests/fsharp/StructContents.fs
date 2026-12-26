/// Structs that hold options or other structs, collections of them, and
/// tuples of more than two items. A false claim beside each feature.
module StructContents

open System

[<Struct>]
type Spot = { X: int64; Y: int64 }

[<Struct>]
type Bin = { Size: int64; Limit: int option; Floor: Spot }

[<Struct>]
type Tray = { Depth: int64; Slots: int voption }

type Owner = { Name: string }

[<Struct>]
type Tagged = { Code: int; By: Owner option }

[<Struct>]
type Outcome = { Tries: int; Last: Result<string, string> }

type Shelf = { Bin: Bin; Row: int }

// An option in a struct.

let limitOf (b: Bin) = match b.Limit with Some n when n >= 60 && n <= 100 -> n | _ -> 75

[<Prove>]
let limitInRange (b: Bin) = limitOf b >= 60 && limitOf b <= 100

[<ProveFails("returns false")>]
let limitWrong (b: Bin) = limitOf b < 100

[<ProveFails("returns false")>]
let limitAlwaysSet (b: Bin) = b.Limit.IsSome

[<ProveFails("returns false")>]
let limitNeverSet (b: Bin) = b.Limit.IsNone

[<Prove>]
let limitRoundTrip (n: int) (s: Spot) =
    let b = { Size = 3L; Limit = Some n; Floor = s }
    b.Limit = Some n && b.Floor.Y = s.Y && b.Size = 3L

[<Prove>]
let copyKeepsLimit (b: Bin) = { b with Size = 0L }.Limit = b.Limit

[<ProveFails("returns false")>]
let copyDropsLimit (b: Bin) = { b with Limit = None }.Limit = b.Limit

[<Prove>]
let defaultHasNone () = Unchecked.defaultof<Bin>.Limit.IsNone && Unchecked.defaultof<Tray>.Slots.IsNone

[<Prove>]
let traySlots (t: Tray) = match t.Slots with ValueSome n when n > 0 -> n >= 1 | _ -> true

[<ProveFails("returns false")>]
let traySlotsWrong (t: Tray) = match t.Slots with ValueSome n -> n > 0 | ValueNone -> true

[<Prove>]
let limitInsideRecord (s: Shelf) = { s with Row = 1 }.Bin.Limit = s.Bin.Limit

[<ProveFails("returns false")>]
let limitInsideRecordWrong (s: Shelf) (t: Shelf) = s.Bin.Limit = t.Bin.Limit

[<Prove>]
let ownerStays (t: Tagged) =
    match { t with Code = 1 }.By, t.By with
    | Some a, Some b -> Object.ReferenceEquals(a, b)
    | None, None -> true
    | _ -> false

[<ProveFails("returns false")>]
let ownersDiffer (t: Tagged) (u: Tagged) =
    match t.By, u.By with
    | Some a, Some b -> not (Object.ReferenceEquals(a, b))
    | _ -> true

// default(Outcome) holds Ok null, which a checked result never does.
[<ProveFails("skipped: of type Microsoft.FSharp.Core.FSharpResult")>]
let resultInStruct (o: Outcome) = o.Tries = o.Tries

// Structs inside array elements.

[<Struct>]
type Placed = { At: Spot; Weight: int64 }

type Crate = { Corner: Spot; Load: int64 }

[<Prove>]
let writeElement (ps: Placed array) (p: Placed) =
    Prove.Assume(ps.Length = 2)
    let other = ps.[1].At.Y
    ps.[0] <- p
    ps.[0].At.X = p.At.X && ps.[0].Weight = p.Weight && ps.[1].At.Y = other

[<ProveFails("returns false")>]
let elementsAlike (ps: Placed array) = ps.Length < 2 || ps.[0].At.X = ps.[1].At.X

[<ProveFails("returns false")>]
let sameArray (ps: Placed array) (qs: Placed array) =
    Prove.Assume(ps.Length > 0 && qs.Length > 0 && qs.[0].At.Y = 0L)
    ps.[0] <- { At = { X = 1L; Y = 1L }; Weight = 1L }
    qs.[0].At.Y = 0L

[<Prove>]
let allAboveFloor (cs: Crate array) (i: int) =
    Prove.Assume(cs |> Array.forall (fun c -> c.Corner.Y >= 0L))
    Prove.Assume(i >= 0 && i < cs.Length)
    cs.[i].Corner.Y >= 0L

[<ProveFails("returns false")>]
let allAboveFloorWrong (cs: Crate array) (i: int) =
    Prove.Assume(cs |> Array.forall (fun c -> c.Corner.Y >= 0L))
    Prove.Assume(i >= 0 && i < cs.Length)
    cs.[i].Corner.X >= 0L

[<Prove>]
let elementCorner (cs: Crate array) (i: int) =
    Prove.Assume(i >= 0 && i < cs.Length)
    let c = cs.[i]
    c.Corner.X = cs.[i].Corner.X && { c with Load = 0L }.Corner.Y = c.Corner.Y

[<Prove>]
let allPlacedAbove (ps: Placed array) (i: int) =
    Prove.Assume(i >= 0 && i < ps.Length)
    Prove.Assume(ps |> Array.forall (fun p -> p.At.Y >= 0L && p.Weight > 0L))
    ps.[i].At.Y >= 0L && ps.[i].Weight > 0L

[<Prove>]
let binLimits (bs: Bin array) (b: Bin) =
    Prove.Assume(bs.Length = 2)
    let other = bs.[1].Limit
    bs.[0] <- b
    bs.[0].Limit = b.Limit && bs.[1].Limit = other

[<ProveFails("returns false")>]
let binLimitsAlike (bs: Bin array) = bs.Length < 2 || bs.[0].Limit = bs.[1].Limit

[<ProveFails("skipped: an array of StructContents/Tagged needs")>]
let taggedArray (ts: Tagged array) = ts.Length >= 0

/// `this` may be the Spot inside an element, so the write could reach it.
[<Struct>]
type Cursor =
    val mutable Pos: int64
    new (p) = { Pos = p }

    [<ProveFails("skipped: the struct receiver may be an element")>]
    member this.Untouched(cells: Cell array) =
        Prove.Assume(cells.Length > 0)
        let before = this.Pos
        cells.[0] <- Cell(Cursor(before + 1L), 0L)
        this.Pos = before

    [<ProveFails("skipped: the struct receiver may be an element of a list")>]
    member this.UntouchedByList(cells: ResizeArray<Cursor>) =
        Prove.Assume(cells.Count > 0)
        let before = this.Pos
        cells.[0] <- Cursor(before + 1L)
        this.Pos = before

    member this.Advance() = this.Pos <- this.Pos + 1L

and [<Struct>] Cell =
    val Inner: Cursor
    val Extra: int64
    new (c, e) = { Inner = c; Extra = e }

[<AllowNullLiteral; Sealed>]
type Slider() =
    [<DefaultValue>]
    val mutable Mark: Cursor

/// An element's copy must not absorb the write.
[<ProveFails("skipped: only direct field reads on reference array elements")>]
let advanceInPlace (ss: Slider array) =
    Prove.Assume(ss.Length > 0 && not (isNull ss.[0]))
    let old = ss.[0].Mark.Pos
    ss.[0].Mark.Advance()
    ss.[0].Mark.Pos = old

// An unread reference can share its target with any other input.
type Parcel = { Corner: Spot; Label: Owner }

[<Prove>]
let parcelHeight (ps: Parcel array) (i: int) =
    Prove.Assume(ps |> Array.forall (fun p -> p.Corner.Y >= 0L))
    Prove.Assume(i >= 0 && i < ps.Length)
    ps.[i].Corner.Y >= 0L

[<ProveFails("returns false")>]
let parcelHeightWrong (ps: Parcel array) = ps.Length = 0 || ps.[0].Corner.Y >= 0L

[<ProveFails("skipped: reading an object reference from a record array element")>]
let parcelOwner (ps: Parcel array) (owner: Owner) =
    ps.Length = 0 || not (Object.ReferenceEquals(ps.[0].Label, owner))

let hasLower (ps: Parcel array) (height: int64) =
    let mutable i = 0
    let mutable found = false
    while not found && i < ps.Length do
        if ps.[i].Corner.Y < height then found <- true
        i <- i + 1
    found

[<Prove>]
let noneBelow (ps: Parcel array) (height: int64) =
    Prove.Assume(ps |> Array.forall (fun p -> p.Corner.Y >= height))
    not (hasLower ps height)

// The reference read is unreachable only under the universal premise.
[<Prove>]
let unreachableOwner (ps: Parcel array) (height: int64) (owner: Owner) =
    Prove.Assume(ps |> Array.forall (fun p -> p.Corner.Y >= height))
    if hasLower ps height then Object.ReferenceEquals(ps.[0].Label, owner) else true

[<ProveFails("skipped: reading an object reference from a record array element")>]
let reachableOwner (ps: Parcel array) (height: int64) (owner: Owner) =
    Prove.Assume(ps |> Array.forall (fun p -> p.Corner.Y >= height))
    if hasLower ps (height + 1L) then Object.ReferenceEquals(ps.[0].Label, owner) else true

[<Prove>]
let oneBelow (ps: Parcel array) (height: int64) (i: int) =
    Prove.Assume(i >= 0 && i < ps.Length && ps.[i].Corner.Y < height)
    hasLower ps height

[<ProveFails("returns false")>]
let ignoresLast (ps: Parcel array) =
    Prove.Assume(ps.Length = 2 && ps.[0].Corner.Y = 0L && ps.[1].Corner.Y = -1L)
    not (hasLower ps 0L)

// A ResizeArray of structs.

[<Prove>]
let addTwo (a: Spot) (b: Spot) =
    let out = ResizeArray<Spot>()
    out.Add a
    out.Add b
    out.Count = 2 && out.[0].X = a.X && out.[0].Y = a.Y && out.[1].X = b.X && out.[1].Y = b.Y

[<ProveFails("returns false")>]
let addTwoWrong (a: Spot) (b: Spot) =
    let out = ResizeArray<Spot>()
    out.Add a
    out.Add b
    out.[1].X = a.X

[<Prove>]
let insertAndRemove (a: Spot) (b: Spot) =
    let out = ResizeArray<Spot>()
    out.Add a
    out.Insert(0, b)
    let first = out.[0].Y
    out.RemoveAt 0
    first = b.Y && out.Count = 1 && out.[0].X = a.X

[<ProveFails("indexes a list out of range")>]
let readPastEnd (a: Spot) =
    let out = ResizeArray<Spot>()
    out.Add a
    out.[1].X = a.X

[<ProveFails("returns false")>]
let sameList (xs: ResizeArray<Spot>) (ys: ResizeArray<Spot>) =
    Prove.Assume(xs.Count > 0 && ys.Count > 0 && ys.[0].X = 0L)
    xs.[0] <- { X = 1L; Y = 1L }
    ys.[0].X = 0L

// The runtime's padding decides how many of these fit.
[<Struct>]
type Uneven = { Wide: int64; Narrow: int }

[<ProveFails("skipped: new System.Collections.Generic.List`1")>]
let unevenList (u: Uneven) =
    let out = ResizeArray<Uneven>()
    out.Add u
    out.Count = 1

[<ProveFails("skipped: List<Spot>.Contains")>]
let findInList (a: Spot) =
    let out = ResizeArray<Spot>()
    out.Add a
    out.Contains a

// Tuples of three to seven items.

let order3 (a: int) (b: int) (c: int) = if a <= b then (a, b, c) else (b, a, c)

[<Prove>]
let tupleItems (a: int) (b: int) (c: int) =
    let (x, y, z) = order3 a b c
    x <= y && z = c

[<ProveFails("returns false")>]
let tupleItemsWrong (a: int) (b: int) (c: int) =
    let (_, y, z) = order3 a b c
    y <= z

let before (a: Bin) (b: Bin) = (a.Size, a.Floor.X, a.Floor.Y) < (b.Size, b.Floor.X, b.Floor.Y)

[<Prove>]
let beforeByItem (a: Bin) (b: Bin) =
    before a b = (a.Size < b.Size || a.Size = b.Size && (a.Floor.X < b.Floor.X || a.Floor.X = b.Floor.X && a.Floor.Y < b.Floor.Y))

[<Prove>]
let beforeOneWay (a: Bin) (b: Bin) = not (before a b && before b a)

[<ProveFails("returns false")>]
let beforeEitherWay (a: Bin) (b: Bin) = before a b || before b a

[<Prove>]
let notAfterIsReflexive (a: int) (b: byte) (c: char) = (a, b, c) <= (a, b, c) && (a, b, c) >= (a, b, c)

// byte and char have no negative values: 200 comes after 100.
[<Prove>]
let unsignedItems (a: int) = (a, 100uy, 'b') < (a, 200uy, 'a') && (a, 1uy, '\u9000') > (a, 1uy, 'a')

[<ProveFails("skipped: tuple comparison of type String")>]
let textItems (a: string) (b: string) = (a, 1, 2) < (b, 1, 2)

[<ProveFails("allocates"); NoAlloc>]
let tupleAllocates (a: int) (b: int) (c: int) =
    let t = order3 a b c
    let (x, _, _) = t
    x <= a

// Wrapper identity is stable across input rows, but equal values can
// live in distinct wrappers. A later write may store a fresh wrapper.
type BinRow = { Limit: int option }

[<Prove>]
let sharedInputLimit (bs: Bin array) =
    Prove.Assume(bs.Length = 2)
    not (Object.ReferenceEquals(bs.[0].Limit, bs.[1].Limit)) || bs.[0].Limit = bs.[1].Limit

[<Prove>]
let sharedClassLimit (rows: BinRow array) (b: Bin) =
    Prove.Assume(rows.Length = 1)
    not (Object.ReferenceEquals(rows.[0].Limit, b.Limit)) || rows.[0].Limit = b.Limit

[<Prove>]
let freshInputLimit (bs: Bin array) (n: int) =
    Prove.Assume(bs.Length = 1)
    not (Object.ReferenceEquals(bs.[0].Limit, Some n))

[<Prove>]
let storeFreshLimit (bs: Bin array) (n: int) =
    Prove.Assume(bs.Length = 2)
    let old = bs.[1].Limit
    let fresh = Some n
    bs.[0] <- { bs.[0] with Limit = fresh }
    Object.ReferenceEquals(bs.[0].Limit, fresh) && bs.[0].Limit = Some n &&
        Object.ReferenceEquals(bs.[1].Limit, old) && not (Object.ReferenceEquals(old, fresh))

[<ProveFails("returns false")>]
let distinctInputLimits (bs: Bin array) =
    Prove.Assume(bs.Length = 2 && bs.[0].Limit = Some 7 && bs.[1].Limit = Some 7)
    Object.ReferenceEquals(bs.[0].Limit, bs.[1].Limit)

[<ProveFails("returns false")>]
let aliasedInputLimits (bs: Bin array) =
    Prove.Assume(bs.Length = 2 && bs.[0].Limit = Some 7 && bs.[1].Limit = Some 7)
    not (Object.ReferenceEquals(bs.[0].Limit, bs.[1].Limit))

[<Prove>]
let sharedAcrossArrays (left: Bin array) (right: Bin array) (i: int) (j: int) =
    Prove.Assume(i >= 0 && i < left.Length && j >= 0 && j < right.Length)
    let a, b = left.[i].Limit, right.[j].Limit
    not (Object.ReferenceEquals(a, b)) || a = b

[<Struct>]
type MixedLimits = { First: bool option; Second: int64 option }

[<Prove>]
let differentLimitTypes (bs: MixedLimits array) =
    Prove.Assume(bs.Length = 1)
    let a, b = bs.[0].First, bs.[0].Second
    a.IsNone || b.IsNone || not (Object.ReferenceEquals(a, b))
