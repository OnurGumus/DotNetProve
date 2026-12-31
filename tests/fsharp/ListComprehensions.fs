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

[<Prove>]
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

[<Prove>]
let yieldBang (a: int64 option) (b: int64 option) =
    let all = [ yield! Option.toList a
                yield! Option.toList b ]
    match a with
    | Some x -> List.min all <= x
    | _ -> true

[<Prove>]
let yieldOrder (x: int) (y: int) =
    let xs = [ yield y
               yield! [x; y]
               yield x ]
    xs.Length = 4 && xs[0] = y && xs[1] = x && xs[2] = y && xs[3] = x

[<ProveFails("returns false")>]
let wrongYieldOrder () =
    let xs = [ yield! [1; 2]
               yield! [3] ]
    xs.Head = 3

[<Prove>]
let yieldedRecords (a: Part) (b: Part) =
    let xs = [ yield! [a; b]
               yield! [a] ]
    Object.ReferenceEquals(xs[1], b) && Object.ReferenceEquals(xs[2], a)

[<Prove>]
let yieldedText (a: string) (b: string) =
    let xs = [ yield! [a; b]
               yield a ]
    xs[1] = b && xs[2] = a

// Independent choices must share the part collected before each branch.
[<Prove>]
let conditionalBlocks (mask: int) =
    let ys = [ yield 1
               if mask &&& 1 <> 0 then yield! [2; 2]
               if mask &&& 2 <> 0 then yield! [3; 3]
               if mask &&& 4 <> 0 then yield! [4; 4]
               if mask &&& 8 <> 0 then yield! [5; 5]
               if mask &&& 16 <> 0 then yield! [6; 6]
               if mask &&& 32 <> 0 then yield! [7; 7]
               if mask &&& 64 <> 0 then yield! [8; 8]
               if mask &&& 128 <> 0 then yield! [9; 9]
               if mask &&& 256 <> 0 then yield! [10; 10]
               if mask &&& 512 <> 0 then yield! [11; 11]
               if mask &&& 1024 <> 0 then yield! [12; 12]
               if mask &&& 2048 <> 0 then yield! [13; 13]
               if mask &&& 4096 <> 0 then yield! [14; 14]
               if mask &&& 8192 <> 0 then yield! [15; 15]
               if mask &&& 16384 <> 0 then yield! [16; 16]
               if mask &&& 32768 <> 0 then yield! [17; 17] ]
    ys.Head = 1

[<Prove>]
let optionalBlock (keep: bool) (xs: int list) =
    if keep && xs.Length > Int32.MaxValue - 2 then true
    else
        let ys = [ yield 1
                   if keep then yield! xs
                   yield 2 ]
        ys.Head = 1 && ys[ys.Length - 1] = 2 &&
            (not keep || xs.IsEmpty || ys[1] = xs.Head)

[<Prove>]
let computedText (value: string) =
    if value.Length > 5 then true
    else
        let mutable c = Unchecked.defaultof<ListCollector<string>>
        c.Add(value + "x")
        let ys = c.Close()
        ys.Length = 1 && ys.Head.Length = value.Length + 1 && ys.Head[value.Length] = 'x'

[<Prove>]
let computedBlock (value: string) (keep: bool) =
    if value.Length > 5 then true
    else
        let ys = [ if keep then yield! [value + "x"; value + "yz"]
                   yield value ]
        if keep then
            ys.Head.Length = value.Length + 1 && ys[1].Length = value.Length + 2 &&
            ys.Head[value.Length] = 'x' && ys[1][value.Length + 1] = 'z'
        else ys.Head = value

[<Prove>]
let alternativeBlocks (keep: bool) (x: int) =
    let ys = [ yield x
               if keep then yield! [1; 2] else yield! [3]
               yield 4 ]
    ys.Head = x && ys[1] = (if keep then 1 else 3) &&
        ys[2] = (if keep then 2 else 4) && ys[ys.Length - 1] = 4

// Option.toList has a symbolic length. The collector must keep the
// contents of the computed element even when it reads by index.
[<Prove>]
let indexedComputedText (value: string) (keep: bool) (emit: bool) =
    if value.Length > 5 then true
    else
        let a = if keep then Some (value + "x") else None
        let ys = [ if emit then yield! Option.toList a
                   yield value ]
        if emit && keep then ys.Length = 2 && ys.Head[value.Length] = 'x'
        else ys.Length = 1 && ys.Head = value

[<ProveFails("returns false")>]
let wrongIndexedText (value: string) (keep: bool) =
    if value.Length > 5 then true
    else
        let a = if keep then Some (value + "x") else None
        let ys = [ yield "first"
                   yield! Option.toList a ]
        not keep || ys[1][value.Length] = 'y'
