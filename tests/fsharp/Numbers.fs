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
