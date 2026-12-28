module Composition

open System
open System.Diagnostics.Contracts
open System.Threading.Tasks

type Key = { Code: string }
type Pair = { Key: Key; Note: string option }

let fine (r: Result<'a, string>) = match r with Ok _ -> true | Error e -> e <> ""

let options (s: string) : Result<string option * string option, string> =
    Contract.Ensures(fine (Contract.Result<Result<string option * string option, string>>()))
    if s = "" then Error "empty" else Ok(Some s, None)

let record (s: string) : Result<Key * string, string> =
    Contract.Ensures(fine (Contract.Result<Result<Key * string, string>>()))
    if s = "" then Error "empty" else Ok({ Code = s }, s)

let inRecord (s: string) : Result<Pair, string> =
    Contract.Ensures(fine (Contract.Result<Result<Pair, string>>()))
    if s = "" then Error "empty" else Ok { Key = { Code = s }; Note = None }

let half (n: int) =
    Contract.Requires(n >= 0)
    n / 2

let handler (time: TimeProvider) (n: int) : Task<int> =
    task {
        if time.GetUtcNow().Year > 2000 then return half n
        else return 0
    }

[<Prove>]
let optionsCaller s = fine (options s)

[<Prove>]
let recordCaller s = fine (record s)

let validFields (r: Result<Key * string option, string>) =
    match r with Ok(key, Some s) -> key.Code = s | _ -> true

let fields (s: string) : Result<Key * string option, string> =
    Contract.Ensures(validFields (Contract.Result<Result<Key * string option, string>>()))
    Ok({ Code = s }, if s = "" then None else Some s)

[<Prove>]
let fieldsCaller s = validFields (fields s)

[<ProveFails("breaks its Ensures")>]
let badFields () : Result<Key * string option, string> =
    Contract.Ensures(validFields (Contract.Result<Result<Key * string option, string>>()))
    Ok({ Code = "first" }, Some "other")

[<ProveFails("returns false")>]
let unspecifiedOption () =
    match fields "" with Ok(_, None) -> false | _ -> true

let guardedHandler (time: TimeProvider) (n: int) : Task<int> =
    task {
        if not (isNull time) && time.GetUtcNow().Year > 2000 && n >= 0 then return half n
        else return 0
    }

[<Prove>]
let utcOffset (time: TimeProvider) = isNull time || time.GetUtcNow().Offset.Ticks = 0L

[<ProveFails("returns false")>]
let independentReads (time: TimeProvider) =
    isNull time || time.GetUtcNow().UtcTicks = time.GetUtcNow().UtcTicks

[<ProveFails("of null")>]
let missingClock () = (null: TimeProvider).GetUtcNow().UtcTicks >= 0L

[<Sealed>]
type FixedClock() =
    inherit TimeProvider()
    override _.GetUtcNow() = DateTimeOffset(2020, 1, 1, 0, 0, 0, TimeSpan.Zero)

[<Prove>]
let knownOverride (clock: FixedClock) = clock.GetUtcNow().Year = 2020

[<ProveFails("returns false")>]
let independentItems () =
    match options "abc" with
    | Ok pair when not (obj.ReferenceEquals(pair, null)) -> Option.isSome (fst pair) = Option.isSome (snd pair)
    | _ -> true
