module Coverage

open System.Diagnostics.Contracts

let impossible (n: int) =
    Contract.Requires(n >= 0)
    Contract.Requires(n < 0)
    n + 1

[<Prove>]
let empty (n: int) =
    Prove.Assume((n = 1))
    Prove.Assume((n = 2))
    false

[<Prove>]
let redundant (n: int) =
    Prove.Assume(n > 0)
    Prove.Assume(n >= 0)
    if n = 0 then Contract.Assert(false)
    n > 0
