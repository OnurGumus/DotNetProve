module Infer

[<NoOverflow>]
let next (n: int) = n + 1

let divide (n: int) = 100 / n
let at (a: int array) (i: int) = a[i]
let positive (n: int) = n > 0
let clamp (n: int) = if n < 0 then 0 else n
let keyword (``type``: int) = 100 / ``type``
