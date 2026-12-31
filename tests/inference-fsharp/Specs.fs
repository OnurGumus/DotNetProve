module Infer

[<NoOverflow>]
let next (n: int) = n + 1

let divide (n: int) = 100 / n
let at (a: int array) (i: int) = a[i]
let positive (n: int) = n > 0
let clamp (n: int) = if n < 0 then 0 else n
let keyword (``type``: int) = 100 / ``type``

let escaped (``mod``: int) (``__LINE__``: int) = ``mod`` / ``__LINE__``

// Release copies same into increment. Its Ensures is not increment's own.
module Copies =
    open System.Diagnostics.Contracts

    let same (n: int) =
        Contract.Ensures((Contract.Result<int>() = n))
        n

    let increment (n: int) = if n > 10 then 10 else same n
