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
