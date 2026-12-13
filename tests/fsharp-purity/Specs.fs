module Convention

open System.Diagnostics.Contracts
open System.Threading.Tasks

type Counter = { mutable Count: int }
type Flag = Yes | No

let choose (n: int) = if n > 0 then Yes else No

let small (n: int) = n < 8
let increment (c: Counter) =
    c.Count <- c.Count + 1
    c.Count

let printAndReturn (n: int) =
    printfn "%d" n
    n

let log (n: int) = printfn "%d" n
let read () = 42
let curried (n: int) () = n
let firstUnit () (n: int) = n
let asTask (n: int) = Task.FromResult(n)
let asPlainTask (n: int) : Task = Task.FromResult(n)
let asValueTask (n: int) = ValueTask<int>(n)
let asPlainValueTask (_: int) = ValueTask()
let asAsync (n: int) = async { return n }

[<Pure>]
let explicitUnit () = printfn "side effect"

[<Pure>]
let explicitCurried (c: Counter) () =
    c.Count <- 0
    c.Count

// The convention leaves ordinary contract checks in place.
let existingContract (c: Counter) =
    Contract.Requires(c.Count >= 0)
    c.Count <- 1
