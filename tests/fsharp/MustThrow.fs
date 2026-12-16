module RequiredExceptions

open System

let private validate (n: int) =
    if n < 0 then raise (ArgumentOutOfRangeException("n"))
    n

[<MustThrow(typeof<ArgumentOutOfRangeException>)>]
let rejectNegative (n: int) =
    Prove.Assume(n < 0)
    validate n

[<MustThrow(typeof<ArgumentOutOfRangeException>); ProveFails("returns normally")>]
let acceptsZero (n: int) =
    Prove.Assume(n <= 0)
    validate n

[<MustThrow(typeof<ArgumentException>); ProveFails("throws System.InvalidOperationException instead")>]
let wrongType () : unit = raise (InvalidOperationException())

[<MustThrow(typeof<DivideByZeroException>)>]
let zeroDivisorMustThrow (n: int) =
    Prove.Assume((n = 0))
    100 / n
