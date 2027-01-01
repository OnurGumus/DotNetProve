module Notes

open System
open System.Diagnostics.Contracts

let fits (result: Result<string, string>) =
    match result with
    | Ok text -> text.Length <= 100
    | Error message -> message <> ""

let note (value: string) : Result<string, string> =
    Contract.Requires(not (isNull value) && value.Length <= 100)
    Contract.Ensures(fits (Contract.Result<Result<string, string>>()))
    if not (String.IsNullOrWhiteSpace value) then Ok value else Error "blank"

let short (value: string) : Result<string, string> =
    Contract.Requires(not (isNull value))
    Contract.Ensures((match Contract.Result<Result<string, string>>() with Ok text -> text.Length <= 100 | Error _ -> true))
    if value.Length <= 100 then Ok value else Error "long"

let checkedNote (value: string) : Result<string, string> =
    if String.IsNullOrWhiteSpace value then Error "blank" else short value

[<Prove>]
let checkedNoteFits (value: string) =
    match checkedNote value with
    | Ok text -> text.Length <= 100
    | Error _ -> true

[<NoCompilerInlining>]
let inRange n = n >= 0 && n < 20

let unionFlags (left: int) (right: int) =
    Contract.Ensures(Contract.Result<int>() = (left ||| right))
    left ||| right

let weakUnion (left: int) (right: int) =
    Contract.Requires(left >= 0 && right >= 0)
    Contract.Ensures(Contract.Result<int>() >= 0)
    left ||| right

let addThree n =
    Contract.Requires(inRange n)
    Contract.Ensures(Contract.Result<int>() = n + 3)
    n + 3

[<NoCompilerInlining>]
let positive n = n > 0

[<NoCompilerInlining>]
let aboveThree n = positive (n - 3)

[<Prove>]
let aboveThreeBoundary () = not (aboveThree 3) && aboveThree 4

// Independent uses of this promise could produce different numbers.
[<NoCompilerInlining>]
let alwaysZero (_n: int) =
    Contract.Ensures(Contract.Result<int>() >= 0)
    0

let throughConstant n = alwaysZero (n + 3)

[<NoCompilerInlining>]
let assumed n =
    Contract.Assume(n >= 0)
    n

[<NoCompilerInlining>]
let throughAssumption n = assumed n > 3

[<Prove>]
let assumedBoundary () = not (throughAssumption 3)

[<NoCompilerInlining>]
let broken n =
    Contract.Ensures(Contract.Result<int>() > n)
    n

let throughBroken n = broken (n + 3)

// A changed branch reaches a weak summary on the only input the
// spec checks. The helper body still returns exactly zero.
[<NoCompilerInlining>]
let zeroBranch n = if n = 0 then 0 else alwaysZero n

[<Prove>]
let zeroCase () = zeroBranch 0 = 0

let zeroPromise n =
    Contract.Requires((n = 0))
    Contract.Ensures(Contract.Result<int>() = 0)
    if n = 0 then 0 else alwaysZero n

// These wrappers have no arithmetic or branch in their implementation.
[<NoCompilerInlining>]
let identity64 (value: uint64) = value

let exactForward value =
    Contract.Ensures(Contract.Result<uint64>() = value)
    identity64 value

let weakForward value =
    Contract.Ensures(Contract.Result<uint64>() <= value)
    identity64 value

let zeroForward n =
    Contract.Ensures(Contract.Result<int>() >= 0)
    alwaysZero n

// Adjacent modes leave the result unchanged. The return edit must still run.
[<NoCompilerInlining>]
let selectValue mode (value: int) = if mode = 0 then 0 else value

let forwardMode value =
    Contract.Ensures(Contract.Result<int>() = value)
    selectValue 40 value
