module Equivalence

let half (x: int) = x / 2

[<EquivalentTo(nameof half)>]
let shift (x: int) = x >>> 1

[<EquivalentTo(nameof half)>]
let nonNegative (x: int) =
    Prove.Assume(x >= 0)
    x >>> 1

let multiply (x: uint64) (y: uint64) = x * y

[<EquivalentTo(nameof multiply)>]
let swapped (a: uint64) (b: uint64) = b * a

let isEven (x: int) = x % 2 = 0

[<EquivalentTo(nameof isEven)>]
let lowBit (x: int) = x &&& 1 = 0
