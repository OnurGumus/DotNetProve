// Struct tuples, generated record equality and products of equal factors,
// as they appear in geometry code with small value types.
module StructValues

open System
open System.Runtime.CompilerServices

[<Struct>]
type Point = { X: int64; Y: int64 }

[<Struct>]
type Box = { Corner: Point; Width: int64; Sealed: bool }

type Placed = { Box: Box; Layer: int }

type Load = { First: Placed; Count: int }

let sort2 (a: int64) (b: int64) = if a <= b then struct (a, b) else struct (b, a)

let sort3 (a: int64) (b: int64) (c: int64) =
    if a <= b then
        if b <= c then struct (a, b, c)
        elif a <= c then struct (a, c, b)
        else struct (c, a, b)
    elif a <= c then struct (b, a, c)
    elif b <= c then struct (b, c, a)
    else struct (c, b, a)

[<Prove>]
let sortsThree (a: int64) (b: int64) (c: int64) =
    let struct (x, y, z) = sort3 a b c
    x <= y && y <= z

// Swapping the last two results loses the order.
[<ProveFails("returns false")>]
let sortsThreeWrong (a: int64) (b: int64) (c: int64) =
    let struct (x, y, z) = sort3 a b c
    x <= z && z <= y

/// A box fits in some orientation exactly when its sorted sides fit.
[<Prove>]
let sortedFit (w: int64) (h: int64) (l: int64) (cw: int64) (ch: int64) (cl: int64) =
    let struct (i0, i1, i2) = sort3 w h l
    let struct (c0, c1, c2) = sort3 cw ch cl
    let fits a b c = a <= cw && b <= ch && c <= cl
    let turned = fits w h l || fits w l h || fits h w l || fits h l w || fits l w h || fits l h w
    (i0 <= c0 && i1 <= c1 && i2 <= c2) = turned

// Items of different widths, one of them a struct.
[<Prove>]
let mixedItems (flag: bool) (small: byte) (p: Point) (x: float) =
    let struct (a, b, c, d) = if flag then struct (flag, small, p, x) else struct (false, 0uy, p, x)
    a = flag && (not flag || b = small) && c.X = p.X && c.Y = p.Y && (d = x || Double.IsNaN x)

[<ProveFails("returns false")>]
let mixedItemsWrong (flag: bool) (small: byte) (p: Point) =
    let struct (_, b, c) = if flag then struct (flag, small, p) else struct (false, 0uy, p)
    b = small && c.X = p.X

[<Prove>]
let tupleInput (pair: struct (int * int64)) =
    let struct (a, b) = pair
    let struct (c, d) = struct (b, a)
    a = d && b = c

[<ProveFails("returns false")>]
let tupleInputWrong (pair: struct (int * int64)) =
    let struct (a, b) = pair
    int64 a = b

[<MethodImpl(MethodImplOptions.NoInlining)>]
let divide (n: int) (d: int) =
    let q = n / d
    struct (q, n - q * d)

[<Prove>]
let remainderInRange (n: int) (d: int) =
    Prove.Assume(n >= 0 && n <= 1000 && d > 0 && d <= 1000)
    let struct (q, r) = divide n d
    q >= 0 && r >= 0 && r < d

[<NoAlloc>]
let tupleStaysOffTheHeap (a: int64) (b: int64) =
    let struct (x, y) = sort2 a b
    y - x

// A reference inside a struct tuple isn't modelled.
[<ProveFails("skipped: a struct tuple holding StructValues/Placed")>]
let tupleWithReference (a: int64) (p: Placed) =
    let struct (_, q) = if a > 0L then struct (a, p) else struct (0L, p)
    q.Layer = p.Layer

[<Prove>]
let pointEquality (a: Point) (b: Point) = (a = b) = (a.X = b.X && a.Y = b.Y)

[<Prove>]
let boxEquality (a: Box) (b: Box) =
    (a <> b) = (a.Corner.X <> b.Corner.X || a.Corner.Y <> b.Corner.Y || a.Width <> b.Width || a.Sealed <> b.Sealed)

// Generated equality forwards the comparer to each nested record.
[<Prove>]
let loadEquality (a: Load) (b: Load) =
    (a = b) =
        (a.Count = b.Count && a.First.Layer = b.First.Layer && a.First.Box.Width = b.First.Box.Width
         && a.First.Box.Sealed = b.First.Box.Sealed && a.First.Box.Corner.X = b.First.Box.Corner.X
         && a.First.Box.Corner.Y = b.First.Box.Corner.Y)

// One nested field is left out.
[<ProveFails("returns false")>]
let loadEqualityWrong (a: Load) (b: Load) =
    (a = b) =
        (a.Count = b.Count && a.First.Layer = b.First.Layer && a.First.Box.Width = b.First.Box.Width
         && a.First.Box.Sealed = b.First.Box.Sealed && a.First.Box.Corner.X = b.First.Box.Corner.X)

// Equality written by hand is not the generated field comparison.
[<Struct; CustomEquality; NoComparison>]
type Rounded =
    { Value: int }
    override r.Equals(o: obj) = match o with :? Rounded as s -> r.Value / 10 = s.Value / 10 | _ -> false
    override r.GetHashCode() = r.Value / 10

[<ProveFails("skipped: a call to Microsoft.FSharp.Core.LanguagePrimitives/HashCompare::GenericEqualityIntrinsic")>]
let customEquality (a: Rounded) (b: Rounded) = (a = b) = (a.Value = b.Value)

let mix (h: int64) (v: int64) = (h ^^^ v) * 1099511628211L

/// Equal keys can't be told apart by their fingerprints.
[<Prove>]
let equalFingerprints (a: int64) (b: int64) (c: int64) (d: int64) (e: int64) (f: int64) =
    Prove.Assume(a = d && b = e && c = f)
    mix (mix (mix 7L a) b) c = mix (mix (mix 7L d) e) f

// With a fixed second argument, xor and multiplication by an odd
// constant are both one-to-one even when the product wraps.
[<Prove>]
let fixedSecondIsInjective (h: int64) (a: int64) (v: int64) = mix h v <> mix a v || h = a

// Two distinct input pairs can give the same result.
[<ProveFails("returns false")>]
let uniqueFingerprints (h: int64) (v: int64) (a: int64) (b: int64) =
    Prove.Assume(h <> a || v <> b)
    mix h v <> mix a b

[<Prove>]
let mixedProducts (x: int32) (y: int32) (z: int64) =
    (x * y, int64 x * z) = (y * x, z * int64 x)

[<Prove>]
let areaEitherWay (a: int64) (b: int64) (c: int64) (d: int64) = min a b * min c d = min d c * min b a

[<ProveFails("returns false")>]
let areaWrongSide (a: int64) (b: int64) (c: int64) = min a b * c = max b a * c

// Records with several text fields first go to the incremental solver.
type Label = { Id: string; Tag: string; Color: string; Side: int64; Depth: int64 }

let sharedArea (a: Label) (b: Label) = max 0L (min a.Side b.Side) * max 0L (min a.Depth b.Depth)

[<Prove>]
let sharedAreaEitherWay (a: Label) (b: Label) = sharedArea a b = sharedArea b a

// An unknown function has no zero. The usual tactic settles this one.
[<Prove>]
let productWithZero (a: int) (b: int) =
    Prove.Assume(a = 0 || b = 0)
    a * b = 0

[<Prove>]
let boundedProduct (x: int64) (y: int64) (w: int64) (h: int64) =
    Prove.Assume(0L <= x && x <= w && w <= 2147483647L)
    Prove.Assume(0L <= y && y <= h && h <= 2147483647L)
    let p = x * y
    0L <= p && p <= w * h

[<ProveFails("returns false")>]
let productOrderWraps (x: int) (w: int) (h: int) =
    Prove.Assume(x = 1 && w = 65536 && h = 65536)
    x * h <= w * h

[<ProveFails("returns false")>]
let productOrderNegative (x: int64) (w: int64) (h: int64) =
    Prove.Assume(x = -1L && w = 1L && h = 2L)
    let p = x * h
    0L <= p && p <= w * h

[<Prove>]
let signedParts (n: int) = (n / 1000) * 1000 + n % 1000 = n

[<Prove>]
let unsignedParts (n: uint64) = n % 1000UL + (n / 1000UL) * 1000UL = n

[<ProveFails("returns false")>]
let mixedParts (n: int) =
    Prove.Assume((n = -1))
    (n / 1000) * 1000 + int (uint32 n % 1000u) = n

// Each axis chooses the shared interval before multiplying. Only equality
// of the factors matters, even when endpoint arithmetic wraps.
let spanSize (a: int64) (b: int64) (x: int64) (y: int64) =
    max 0L (min (a + x) (b + y) - max a b)

[<Prove>]
let productOfSpans (a: int64) (b: int64) (c: int64) (d: int64)
                   (x: int64) (y: int64) (z: int64) (w: int64) =
    let first = spanSize a b x y * spanSize c d z w
    let second = spanSize b a y x * spanSize d c w z
    first = second
