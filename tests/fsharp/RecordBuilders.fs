module RecordBuilders
open System

[<Struct>]
type Size = { X: int64; Y: int64; Z: int64 }
type Part = { Size: Size; Take: int; Start: int64 }

[<Prove>]
let fresh (a: Part) =
    let chosen = ResizeArray<Part>()
    chosen.Add a
    chosen.Count = 1 && Object.ReferenceEquals(chosen[0], a) && chosen[0].Size.X = a.Size.X

[<Prove>]
let snapshot (a: Part) (b: Part) =
    let chosen = ResizeArray<Part>()
    chosen.Add a
    chosen.Add b
    let before = List.ofSeq chosen
    chosen[0] <- b
    chosen.Clear()
    before.Length = 2 && Object.ReferenceEquals(before.Head, a) &&
        Object.ReferenceEquals(before[1], b) && chosen.Count = 0

[<Prove>]
let constructed (x: int64) =
    let chosen = ResizeArray<Part>()
    let a = { Size = { X = x; Y = 1L; Z = 2L }; Take = 2; Start = 7L }
    chosen.Add a
    let first = (List.ofSeq chosen).Head
    first.Size.X = x && Object.ReferenceEquals(first, a)

[<Prove; ProveFails("returns false")>]
let wrong (a: Part) =
    let chosen = ResizeArray<Part>()
    chosen.Add a
    chosen[0].Take <> a.Take

[<Prove>]
let edits (a: Part) (b: Part) (c: Part) =
    let chosen = ResizeArray<Part>(3)
    chosen.Add a
    chosen.Add b
    let alias = chosen
    alias.Insert(1, c)
    let original = List.ofSeq alias
    chosen.RemoveAt 0
    Object.ReferenceEquals(original[0], a) && Object.ReferenceEquals(original[1], c) &&
        Object.ReferenceEquals(original[2], b) && alias.Count = 2 &&
        Object.ReferenceEquals(alias[0], c) && Object.ReferenceEquals(chosen[1], b)

[<Prove>]
let indexed (a: Part) (b: Part) (i: int) =
    Prove.Assume(i >= 0 && i < 2)
    let chosen = ResizeArray<Part>()
    chosen.Add a
    chosen.Add b
    let snapshot = Seq.toList chosen
    chosen[i] <- a
    Object.ReferenceEquals(snapshot[i], (if i = 0 then a else b)) &&
        Object.ReferenceEquals(chosen[i], a)

[<Prove>]
let emptySnapshot (p: Part) =
    let chosen = ResizeArray<Part>()
    let snapshot = List.ofSeq chosen
    chosen.Add p
    chosen.Add p
    let twice = List.ofSeq chosen
    snapshot.IsEmpty && twice.Length = 2 && Object.ReferenceEquals(twice.Head, twice[1])

[<Prove>]
let nullable (p: Part) =
    let xs = ResizeArray<Part | null>()
    xs.Add null
    xs.Add p
    let saved = List.ofSeq xs
    xs[0] <- p
    isNull saved.Head && Object.ReferenceEquals(saved[1], p)

[<Prove; ProveFails("indexes a list out of range")>]
let afterClear (a: Part) =
    let chosen = ResizeArray<Part>()
    chosen.Add a
    chosen.Clear()
    chosen[0].Take = 0

[<Prove; ProveFails("returns false")>]
let changedSnapshot (a: Part) (b: Part) =
    let chosen = ResizeArray<Part>()
    chosen.Add a
    let snapshot = List.ofSeq chosen
    chosen[0] <- b
    Object.ReferenceEquals(snapshot.Head, b)

[<Prove>]
let separate (a: Part) (b: Part) =
    let x = ResizeArray<Part>()
    let y = ResizeArray<Part>()
    x.Add a
    y.Add b
    Object.ReferenceEquals(x[0], a) && Object.ReferenceEquals(y[0], b)

[<Prove>]
let incoming (xs: ResizeArray<Part>) = xs.Count >= 0

type Writable = { mutable Count: int }

[<Prove>]
let mutableElement (x: Writable) =
    let values = ResizeArray<Writable>()
    values.Add x
    values[0].Count = x.Count

[<ProveFails("returns false")>]
let sharedElement (x: Writable) =
    let values = ResizeArray<Writable>()
    values.Add x
    let before = values[0].Count
    x.Count <- before ^^^ 1
    values[0].Count = before

[<Prove>]
let snapshotDimension (size: Size) =
    let chosen = ResizeArray<Part>()
    chosen.Add { Size = size; Take = 1; Start = 0L }
    (List.ofSeq chosen).Head.Size.X = size.X

[<Prove>]
let nestedMember (a: Part) (b: Part) (i: int) =
    Prove.Assume(i >= 0 && i < 2)
    let chosen = ResizeArray<Part>()
    chosen.Add a
    chosen.Add b
    let saved = List.ofSeq chosen
    saved[i].Size.X = (if i = 0 then a.Size.X else b.Size.X)

[<Prove; ProveFails("returns false")>]
let distinctAllocations (n: int) =
    let chosen = ResizeArray<Part>()
    let part = { Size = { X = 1L; Y = 2L; Z = 3L }; Take = n; Start = 4L }
    chosen.Add part
    chosen.Add { part with Take = n }
    Object.ReferenceEquals(chosen[0], chosen[1])

[<Prove; ProveFails("skipped: List<Part>.Contains")>]
let contains (a: Part) =
    let chosen = ResizeArray<Part>()
    chosen.Add a
    chosen.Contains a

[<Struct>]
type Outer = { Prefix: int64; Inner: Size }
type Nested = { Count: int; Outer: Outer }

[<Prove>]
let nestedOffset (a: Nested) (b: Nested) (i: int) =
    Prove.Assume(i >= 0 && i < 2)
    let xs = ResizeArray<Nested>()
    xs.Add a
    xs.Add b
    let saved = List.ofSeq xs
    saved[i].Outer.Inner.Y = (if i = 0 then a.Outer.Inner.Y else b.Outer.Inner.Y)

[<Prove; ProveFails("returns false")>]
let wrongOffset (a: Nested) (b: Nested) (i: int) =
    Prove.Assume(i >= 0 && i < 2)
    let xs = ResizeArray<Nested>()
    xs.Add a
    xs.Add b
    xs[i].Outer.Inner.Y = b.Outer.Inner.Y
