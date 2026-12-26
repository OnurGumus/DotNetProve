module ListComprehensions

open System
open Microsoft.FSharp.Core.CompilerServices

[<Struct>]
type Size = { X: int64; Y: int64 }

type Part = { Size: Size; Count: int }

[<Prove>]
let optional (x: int) (y: int) =
    let xs = [ if x > 0 then yield x
               if y > 0 then yield y ]
    xs.Length = (if x > 0 then 1 else 0) + (if y > 0 then 1 else 0)
    && (x <= 0 || xs.Head = x)
    && (y <= 0 || xs[xs.Length-1] = y)

[<Prove>]
let candidates (a: Part) (b: Part) =
    let xs = [ if a.Count > 0 then yield a
               yield b ]
    Object.ReferenceEquals(xs.Head, (if a.Count > 0 then a else b))
    && Object.ReferenceEquals(xs[xs.Length - 1], b)

[<Prove>]
let built (size: Size) (n: int) =
    let xs = [ if n > 0 then yield { Size = size; Count = n } ]
    if n <= 0 then xs.IsEmpty
    else xs.Length = 1 && xs.Head.Count = n && xs.Head.Size.X = size.X

[<Prove>]
let reuse (x: int) (y: int) =
    let mutable c = Unchecked.defaultof<ListCollector<int>>
    c.Add x
    let first = c.Close()
    c.Add y
    let second = c.Close()
    first.Length = 1 && first.Head = x &&
        second.Length = 1 && second.Head = y && c.Close().IsEmpty

[<Prove; ProveFails("skipped: copying a live F# list collector")>]
let sharedTail (n: int) =
    let mutable c = Unchecked.defaultof<ListCollector<int>>
    c.Add n
    let mutable d = c
    let saved = d.Close()
    c.Add 3
    c.Close() |> ignore
    saved.Length = 1

[<Prove; ProveFails("returns false")>]
let reversed (x: int) (y: int) =
    let xs = [ if x > 0 then yield x
               yield y ]
    xs.Head = y

[<Prove; ProveFails("returns false")>]
let wrongCandidate (a: Part) (b: Part) =
    let xs = [ if a.Count > 0 then yield a
               yield b ]
    Object.ReferenceEquals(xs.Head, b)

[<Prove>]
let outputOrder (a: int64) (b: int64) (c: int64) (keep: bool) (last: bool) (i: int) =
    let xs = [ yield a
               if keep then yield b
               if last then yield c ]
    i < 0 || i >= xs.Length ||
        xs[i] = (if i = 0 then a elif i = 1 && keep then b else c)

[<Prove>]
let repeated (a: Part) (keep: bool) =
    let xs = [ yield a
               if keep then yield a ]
    xs.Length = (if keep then 2 else 1)
    && Object.ReferenceEquals(xs.Head, xs[xs.Length - 1])

[<Prove>]
let nullable (a: Part) (keep: bool) =
    let xs: (Part | null) list = [ if keep then yield null
                                   yield a ]
    isNull xs.Head = keep && Object.ReferenceEquals(xs[xs.Length - 1], a)

[<Prove>]
let independent (x: int) (y: int) =
    let mutable left = Unchecked.defaultof<ListCollector<int>>
    let mutable right = left
    left.Add x
    right.Add y
    right.Close().Head = y && left.Close().Head = x

[<Prove>]
let narrow (x: int16) (y: int16) (b: bool) =
    let xs = [ if b then yield x
               yield y ]
    xs.Head = (if b then x else y)

[<Prove; ProveFails("returns false")>]
let wrongLength (p: bool) =
    let xs = [ if p then yield 42 ]
    xs.Length = 1

[<NoAlloc; ProveFails("allocates: yields an F# list element")>]
let allocation (n: int) = [ if n > 0 then yield n ]

[<Prove; ProveFails("skipped: an annotated loop changing an F# list collector")>]
let loop (n: int) =
    Prove.Assume(n >= 0)
    let mutable c = Unchecked.defaultof<ListCollector<int>>
    for i = 0 to n - 1 do
        Prove.Invariant(0 <= i && i <= n)
        Prove.Decreases(int64 n - int64 i)
        c.Add i
    c.Close().IsEmpty

[<Prove; ProveFails("skipped: a call to Microsoft.FSharp.Core.CompilerServices.ListCollector`1::AddMany")>]
let many (xs: int list) =
    let mutable c = Unchecked.defaultof<ListCollector<int>>
    c.AddMany xs
    c.Close().Length = xs.Length

[<Prove>]
let wideFirst (x: int64) (y: int64) (keep: bool) =
    let xs = [ if keep then yield x
               yield y ]
    xs.Head = (if keep then x else y) && xs[xs.Length - 1] = y

[<Prove; ProveFails("returns false")>]
let wrongWideFirst (x: uint64) (y: uint64) (keep: bool) =
    let xs = [ if keep then yield x
               yield y ]
    xs[xs.Length - 1] = x
