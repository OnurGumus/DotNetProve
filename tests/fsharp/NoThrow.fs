module ExceptionChecks

open System.Diagnostics.Contracts

[<NoThrow>]
let isZero (n: int) = n = 0

[<NoThrow>]
let divide (x: int) (y: int) =
    Contract.Requires(y <> 0)
    Contract.Requires(x <> System.Int32.MinValue || y <> -1)
    x / y

[<NoThrow>]
let half (x: int) = divide x 2

[<NoThrow; ProveFails("divides MinValue by -1")>]
let nonzeroDivisor (x: int) (y: int) =
    Contract.Requires(y <> 0)
    x / y

[<NoThrow; ProveFails("throws")>]
let rejectZero (n: int) =
    if n = 0 then raise (System.ArgumentException())
    n
