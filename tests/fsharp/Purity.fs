module Purity

open System.Diagnostics.Contracts

// The signature convention is off by default.
let ordinary (n: int) =
    printfn "%d" n
    n

[<Pure>]
let isSmall (n: int) = n < 10

[<Pure>]
let fresh (n: int) =
    let a = Array.zeroCreate<int> 1
    a.[0] <- n
    a

[<Pure; ProveFails("violates [Pure]")>]
let write (a: int array) =
    Contract.Requires(not (isNull (a : _ array | null)) && a.Length = 1)
    a.[0] <- 0

[<Pure; ProveFails("writes to the console")>]
let print () = printfn "hello"

[<Pure; NoAlloc>]
let boxUnit (value: unit) (n: int) =
    if n > 0 then box value else box ()

// A handwritten record query is only selected with --fsharp-purity.
type Reading =
    { mutable Value: int }
    member r.Advance() =
        r.Value <- r.Value + 1
        r.Value
