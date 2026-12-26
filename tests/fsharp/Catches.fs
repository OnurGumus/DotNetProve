module Catches

open System

[<Throws(typeof<OverflowException>)>]
let partial (x: int) (y: int) =
    try x / y
    with :? DivideByZeroException -> 0

[<NoThrow; ProveFails("divides MinValue by -1")>]
let uncaught x y = partial x y

[<NoThrow>]
let both (x: int) (y: int) =
    try x / y
    with
    | :? DivideByZeroException -> 1
    | :? OverflowException -> 2

[<Prove>]
let rightHandler () = both 12 0 = 1 && both Int32.MinValue -1 = 2 && both 12 3 = 4

[<NoThrow>]
let any (x: int) (y: int) =
    try x / y with _ -> 0

[<MustThrow(typeof<ArgumentNullException>)>]
let rethrowExact () : int =
    try raise (ArgumentNullException())
    with :? ArgumentException -> reraise ()

[<MustThrow(typeof<InvalidOperationException>)>]
let translate () : int =
    try raise (ArgumentNullException())
    with :? ArgumentException -> raise (InvalidOperationException())

[<Prove; ProveFails("returns false")>]
let wrongFallback (y: int) =
    try 1 / y = 1 / y
    with :? DivideByZeroException -> false

[<Prove>]
let cleanupOnReturn (n: int) =
    let mutable x = n
    let before =
        try x
        finally x <- 0
    before = n && x = 0

[<Prove; ProveFails("returns false")>]
let cleanupChangesResult () =
    let mutable x = 1
    try
        try raise (ArgumentException())
        finally x <- 2
    with :? ArgumentException -> x = 1

[<Prove>]
let localCatchInCleanup (fail: bool) =
    let mutable x = 0
    let value =
        try
            try
                if fail then raise (ArgumentException())
                17
            finally
                try raise (DivideByZeroException())
                with :? DivideByZeroException -> x <- x + 1
        with :? ArgumentException -> -1
    x = 1 && value = (if fail then -1 else 17)
