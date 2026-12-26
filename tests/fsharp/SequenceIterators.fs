module SequenceIterators

open System
open System.Collections.Generic

[<Prove>]
let first (a: int) (b: int) (step: int) =
    Prove.Assume(step <> 0)
    let e = (seq {a .. step .. b}).GetEnumerator()
    let found = e.MoveNext()
    let expected = if step > 0 then a <= b else a >= b
    found = expected && (not found || e.Current = a)

[<Prove>]
let next (a: int) (b: int) (step: int) =
    Prove.Assume(step <> 0)
    let e = (seq {a .. step .. b}).GetEnumerator()
    let first = e.MoveNext()
    let second = e.MoveNext()
    let n = int64 a + int64 step
    second = (if step > 0 then n <= int64 b else n >= int64 b)
    && (not second || (first && int64 e.Current = n))

[<Prove>]
let alias (n: int) =
    let e = (seq {n .. n}).GetEnumerator()
    let same = e
    let moved = same.MoveNext()
    moved && n = e.Current && not (e.MoveNext()) && not (same.MoveNext())

[<Prove>]
let fresh (n: int) =
    let source = seq {n .. n}
    let x = source.GetEnumerator()
    let y = source.GetEnumerator()
    x.MoveNext() && y.MoveNext() && x.Current = y.Current

[<Prove>]
let dispose (n: int) =
    let e = (seq {n .. n}).GetEnumerator()
    let moved = e.MoveNext()
    e.Dispose()
    moved

[<Prove; ProveFails("reads Current outside enumeration")>]
let before (n: int) =
    let e = (seq {n .. n}).GetEnumerator()
    e.Current = n

[<Prove; ProveFails("reads Current outside enumeration")>]
let after (n: int) =
    let e = (seq {n .. n}).GetEnumerator()
    e.MoveNext() |> ignore
    e.MoveNext() |> ignore
    e.Current = n

[<Prove; ProveFails("returns false")>]
let wrong (n: int) =
    let e = (seq {n .. n}).GetEnumerator()
    e.MoveNext() && e.MoveNext()

[<Prove; ProveFails("skipped: a value of type System.Collections.Generic.IEnumerator")>]
let externalIterator (e: IEnumerator<int>) = e.MoveNext()

[<Struct>]
type Size = { Width: int64; Height: int64 }

[<Prove>]
let structList (a: Size) (b: Size) =
    let e = ([a; b] :> seq<Size>).GetEnumerator()
    e.MoveNext() && e.Current.Width = a.Width &&
        e.MoveNext() && e.Current.Height = b.Height && not (e.MoveNext())

[<Prove>]
let firstItem (xs: int list) =
    let e = (xs :> seq<int>).GetEnumerator()
    let present = e.MoveNext()
    present = (not xs.IsEmpty) && (not present || e.Current = xs.Head)

[<Prove; ProveFails("returns false")>]
let wrongOrder (a: int) (b: int) =
    let e = ([a; b] :> seq<int>).GetEnumerator()
    e.MoveNext() && e.Current = b

[<Prove>]
let ends () =
    let up = (seq {Int32.MaxValue - 1 .. Int32.MaxValue}).GetEnumerator()
    let down = (seq {Int32.MinValue + 1 .. -1 .. Int32.MinValue}).GetEnumerator()
    up.MoveNext() && up.MoveNext() && up.Current = Int32.MaxValue && not (up.MoveNext())
    && down.MoveNext() && down.MoveNext() && down.Current = Int32.MinValue && not (down.MoveNext())

[<Prove>]
let uneven () =
    let e = (seq {Int32.MaxValue .. Int32.MinValue .. Int32.MinValue}).GetEnumerator()
    e.MoveNext() && e.Current = Int32.MaxValue && e.MoveNext() && e.Current = -1
    && not (e.MoveNext()) && not (e.MoveNext())

[<Prove; ProveFails("an integer range with zero step")>]
let zeroStep (n: int) =
    let e = (seq {0 .. n .. 4}).GetEnumerator()
    e.MoveNext() = (n > 0)

[<Prove; ProveFails("skipped: using a disposed sequence enumerator")>]
let disposed (n: int) =
    let e = (seq {n .. n}).GetEnumerator()
    let alias = e
    e.Dispose()
    alias.MoveNext()

[<Prove>]
let conditionalAdvance (a: int) (b: int) (skip: bool) =
    let e = ([a; b] :> seq<int>).GetEnumerator()
    if skip then e.MoveNext() |> ignore
    e.MoveNext() && e.Current = (if skip then b else a)

[<Prove>]
let noCurrent (n: int) =
    let e = (seq {n .. n}).GetEnumerator()
    try
        e.Current |> ignore
        false
    with :? InvalidOperationException -> true

[<NoAlloc; ProveFails("allocates: creates a sequence enumerator")>]
let allocation (xs: int list) =
    let e = (xs :> seq<int>).GetEnumerator()
    e.MoveNext()

[<Prove>]
let savedList (a: int) (b: int) =
    let source = [a; b] :> seq<int>
    let x = source.GetEnumerator()
    let y = source.GetEnumerator()
    x.MoveNext() && x.MoveNext() && y.MoveNext() && x.Current = b && y.Current = a

[<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let private takeFirst (xs: 'a list) =
    let e = (xs :> seq<'a>).GetEnumerator()
    if e.MoveNext() then e.Current else failwith "empty"

[<Prove>]
let genericFirst (a: int) (b: int) = takeFirst [a; b] = a

[<Prove; ProveFails("returns false")>]
let genericWrong (a: int) (b: int) = takeFirst [a; b] = b
