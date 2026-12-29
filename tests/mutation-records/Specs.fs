module Grades
open System.Diagnostics.Contracts

type Problem = { Message: string }

let keeps (count: int) (result: Result<int, 'e>) =
    match result with
    | Ok n -> n = count
    | Error _ -> true

let grade (name: string) (count: int) : Result<int, Problem> =
    Contract.Requires(name.Length <= 100)
    Contract.Ensures(keeps count (Contract.Result<Result<int, Problem>>()))
    if count = 5 then Error { Message = $"{name} is five" }
    elif count < 5 then Error { Message = $"{name} is low" }
    else Ok count

let grades (name: string) (count: int) : Result<int, Problem list> =
    Contract.Requires(name.Length <= 100)
    Contract.Ensures(keeps count (Contract.Result<Result<int, Problem list>>()))
    if count = 5 then Error [ { Message = $"{name} is five" } ]
    elif count < 5 then Error [ { Message = $"{name} is low" } ]
    else Ok count

open System
let limit = DateTimeOffset(2000, 1, 1, 0, 0, 0, TimeSpan.Zero)

let notTooOld (name: string) (time: DateTimeOffset) : Result<DateTimeOffset, string> =
    if time >= limit then Ok time else Error $"{name} is too old"

[<Prove>]
let onlyOldTimesAreRefused (time: DateTimeOffset) =
    match notTooOld "start" time with
    | Ok _ -> time.UtcDateTime.Year >= 2000
    | Error _ -> time.UtcDateTime.Year < 2000

let weakGrade (name: string) (count: int) : Result<int, string> =
    if count > 5 then Ok count else Error $"{name} is low"

[<Prove>]
let keepsSuccess (count: int) = keeps count (weakGrade "start" count)

let untested (name: string) (count: int) : Result<int, string> =
    if count > 5 then Ok count else Error $"{name} is low"

let broken (name: string) (count: int) : Result<int, string> =
    if count > 5 then Ok count else Error $"{name} is low"

[<Prove>]
let wrongSpec (count: int) = Result.isOk (broken "start" count)

[<Deterministic>]
let computedStable (name: string) : Result<int, Problem> =
    Contract.Requires(name.Length <= 100)
    Error { Message = $"{name} is low" }

let mutable variant = 0
let setVariant value = variant <- value

[<Deterministic; ProveFails "different results for the same arguments">]
let computedChanging (name: string) : Result<int, Problem> =
    Contract.Requires(name.Length <= 100)
    if variant = 0 then Error { Message = $"{name} is low" }
    else Error { Message = $"{name} is big" }
