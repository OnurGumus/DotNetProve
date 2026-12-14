module Stable

let mutable offset = 0
let setOffset (n: int) = offset <- n

[<Deterministic>]
let addOffset (n: int) = n + offset

[<Deterministic>]
let cancels (n: int) = n + offset - offset

[<Deterministic>]
let fixedOffset (n: int) =
    Prove.Assume((offset = 1))
    n + offset

[<Deterministic>]
let isEven (n: int) = n % 2 = 0
