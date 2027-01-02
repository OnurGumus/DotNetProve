module Numbers

open System

[<Prove>]
let singleWidens (x: float32) =
    Single.IsNaN x || float32 (float x) = x

[<Prove>]
let doubleDivision (x: float) =
    Double.IsNaN x || Double.IsInfinity x || x = 0.0 || x / x = 1.0

[<Prove>]
let decimalDifference (x: decimal) = x - x = 0.0M

[<Prove>]
let decimalPrice (x: decimal) =
    Prove.Assume(x >= 0M && x <= 100M)
    x + 0.25M > x

[<Prove>]
let halfClassification (x: Half) =
    Half.IsFinite x || Half.IsInfinity x || Half.IsNaN x

[<Prove>]
let positiveSignBit (x: float32) =
    if x > 0.0f then BitConverter.SingleToInt32Bits(x) >= 0
    else true

// Both zeros compare equal, but only negative zero has its high bit set.
[<ProveFails("x = -0")>]
let nonnegativeSignBit (x: float32) =
    if x >= 0.0f then BitConverter.SingleToInt32Bits(x) >= 0
    else true

let inside x = int (x - 0.25f) >= 1 && int (x + 0.25f) < 12

[<Prove>]
let acceptOrKeep old proposed =
    if inside old then
        let next = if inside proposed then proposed else old
        inside next
    else true

[<Prove>]
let branchForm old proposed =
    if inside old then
        if inside proposed then inside proposed else inside old
    else true

[<ProveFails("returns false")>]
let alwaysAccept old proposed =
    Prove.Assume(old = 1.5f && proposed = 0.0f)
    if inside old then inside proposed else true

let clear x y = inside x && inside y

[<Prove>]
let move x y dx dy dt =
    if clear x y then
        let scale = 1.5f - 0.5f * (dx * dx + dy * dy)
        let a, b = x + dx * scale * dt, y + dy * scale * dt
        let u = if clear a y then a else x
        let v = if clear u b then b else y
        clear u v
    else true

[<Prove>]
let positions x y a b =
    if clear x y then
        let u = if clear a y then a else x
        let v = if clear u b then b else y
        clear u v
    else true

let slideTuple x y a b =
    let u = if clear a y then a else x
    let v = if clear u b then b else y
    struct (u, v)

[<Prove>]
let tuplePositions x y a b =
    if clear x y then
        let struct (u, v) = slideTuple x y a b
        clear u v
    else true

[<Struct>]
type Point = { X: float32; Y: float32 }

let slideRecord x y a b =
    let u = if clear a y then a else x
    let v = if clear u b then b else y
    { X = u; Y = v }

[<Prove>]
let recordPositions x y a b =
    if clear x y then
        let p = slideRecord x y a b
        clear p.X p.Y
    else true

// Keeping a rejected proposal on the second axis can leave the grid.
[<ProveFails("returns false")>]
let wrongAxis b =
    Prove.Assume((b = -1.0f))
    let v = if clear 2.0f b then 1.5f else b
    clear 2.0f v

[<Prove>]
let selectedBits choose (x: float32) (y: float32) =
    let a, b = x + y, x - y
    let selected = if choose then a else b
    BitConverter.SingleToInt32Bits(selected) =
        (if choose then BitConverter.SingleToInt32Bits(a) else BitConverter.SingleToInt32Bits(b))

[<Prove>]
let calculatedPositions x y dx dy =
    if clear x y then
        let p = slideRecord x y (x + dx) (y + dy)
        clear p.X p.Y
    else true

[<Prove>]
let normalizedPositions x y dx dy dt =
    if clear x y then
        let scale = 1.5f - 0.5f * (dx * dx + dy * dy)
        let p = slideRecord x y (x + dx * scale * dt) (y + dy * scale * dt)
        clear p.X p.Y
    else true

[<ProveFails("returns false")>]
let overwrittenPosition choose =
    let x = if choose then 1.5f else 2.0f
    let p = { X = x; Y = 3.0f }
    let q = { p with X = -1.0f }
    clear q.X q.Y

[<Prove>]
let productDivided (a: int) (b: int) =
    Prove.Assume(b <> 0)
    int64 a * int64 b / int64 b = int64 a
