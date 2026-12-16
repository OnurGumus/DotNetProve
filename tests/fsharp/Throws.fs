module AllowedExceptions

open System

[<Throws(typeof<ArgumentOutOfRangeException>)>]
let validateCount (n: int) =
    if n < 0 then raise (ArgumentOutOfRangeException("n"))
    n

[<Throws(typeof<ArgumentException>)>]
let alwaysReturns (n: int) = n > 0

[<Throws(typeof<DivideByZeroException>); Throws(typeof<OverflowException>)>]
let divideEither (x: int) (y: int) = x / y

[<Throws(typeof<DivideByZeroException>); ProveFails("throws System.OverflowException outside")>]
let missingOverflow (x: int) (y: int) = x / y

[<Throws(typeof<ArgumentException>); ProveFails("throws System.ArgumentOutOfRangeException outside")>]
let wrongType (n: int) = validateCount n

[<Throws(typeof<IndexOutOfRangeException>)>]
let readChar (i: int) = "abc".[i]
