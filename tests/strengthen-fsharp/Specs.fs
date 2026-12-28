module Rules
open System.Diagnostics.Contracts

let cap (n: int) : int =
    Contract.Ensures(Contract.Result<int>() <= 100 || Contract.Result<int>() <= n)
    if n > 100 then 100 else n

[<NoCompilerInlining>]
let fits (n: int) (value: int) = value <= 100 || value <= n

let capped n =
    Contract.Ensures(fits n (Contract.Result<int>()))
    min n 100

let same n =
    Contract.Requires(fits n n)
    Contract.Ensures(fits n (Contract.Result<int>()))
    n

let strict n =
    Contract.Ensures(Contract.Result<int>() >= n)
    n

let smaller n =
    Contract.Ensures(Contract.Result<int>() <= 100)
    min n 99

[<NoCompilerInlining>]
let valid (r: Result<int,string>) =
    match r with
    | Ok v -> v >= 0
    | Error _ -> true

let alwaysOk n : Result<int,string> =
    Contract.Ensures(valid (Contract.Result<Result<int,string>>()))
    Ok (max n 0)

let sometimesError n : Result<int,string> =
    Contract.Ensures(valid (Contract.Result<Result<int,string>>()))
    if n < 0 then Error "negative" else Ok n

let higher n =
    Contract.Ensures(Contract.Result<int>() >= 0)
    max n 1

let impossible n =
    Contract.Requires(n < 0 && n > 0)
    Contract.Ensures(Contract.Result<int>() <= n)
    n

let broken (n: int) =
    Contract.Ensures(Contract.Result<int>() <= 0)
    n

let negated n =
    Contract.Requires(n < System.Int32.MaxValue)
    Contract.Ensures(not (fits n (Contract.Result<int>())))
    System.Int32.MaxValue

[<NoCompilerInlining>]
let hidesInputs n =
    Contract.Assume(n < 100)
    n <= 100

let unsafeHint n =
    Contract.Ensures(hidesInputs (Contract.Result<int>()))
    min n 100
