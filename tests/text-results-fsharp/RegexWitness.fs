module RegexWitness

open System
open System.Diagnostics.Contracts
open System.Globalization
open System.Text.RegularExpressions

let shorten (text: string) : string = Regex.Replace(text, "([0-9]{7})[0-9]+", "$1")

let readTime (text: string) : DateTimeOffset option =
    match text with
    | null -> None
    | text ->
        let text = shorten text
        match DateTimeOffset.TryParseExact(text, [| "yyyy-MM-dd'T'HH:mm:sszzz" |], CultureInfo.InvariantCulture, DateTimeStyles.None) with
        | true, time -> Some time
        | _ -> None

let isTimeOf (text: string) (time: DateTimeOffset option) : bool =
    match time with
    | Some time ->
        match readTime text with
        | Some read -> read.UtcTicks = time.UtcTicks
        | None -> false
    | None -> true

type Input = { T0: string; T1: string }
type Output = { T0: DateTimeOffset option; T1: DateTimeOffset option }

let areFrom (input: Input) (result: Result<Output, string>) : bool =
    match result with
    | Ok o -> isTimeOf input.T0 o.T0 && isTimeOf input.T1 o.T1
    | Error _ -> true

let read (input: Input) : Result<Output, string> =
    Contract.Ensures(areFrom input (Contract.Result<Result<Output, string>>()))
    Ok { T0 = readTime input.T0; T1 = readTime input.T1 }

[<ProveFails("breaks its Ensures")>]
let swap (input: Input) : Result<Output, string> =
    Contract.Ensures(areFrom input (Contract.Result<Result<Output, string>>()))
    match read input with
    | Ok o -> Ok { o with T0 = o.T1 }
    | Error e -> Error e

// Every digit is erased. A solver that freely chose a successful parse
// could report a bogus counterexample for the timestamp sample.
[<ProveFails("skipped: framework text result inconclusive")>]
let noDigits (text: string) =
    Prove.Assume(not (isNull text))
    let cleaned = Regex.Replace(text, "[0-9]", "")
    let success, _ = DateTimeOffset.TryParseExact(cleaned, "yyyy-MM-dd'T'HH:mm:sszzz", CultureInfo.InvariantCulture, DateTimeStyles.None)
    not success

// Every input becomes 02:05:06 UTC. Check each component independently
// so a second read agreeing with an invented parse cannot mask the error.
let fixedTime (text: string) =
    Prove.Assume(not (isNull text))
    let stamp = Regex.Replace(text, @"\A[\s\S]*\z", "2001-02-03T04:05:06+02:00")
    DateTimeOffset.TryParseExact(stamp, "yyyy-MM-dd'T'HH:mm:sszzz", CultureInfo.InvariantCulture, DateTimeStyles.None)

[<ProveFails("skipped: framework text result inconclusive")>]
let fixedInstant text =
    let ok, time = fixedTime text
    not ok || time.UtcTicks = 631167627060000000L

[<ProveFails("skipped: framework text result inconclusive")>]
let fixedOffset text =
    let ok, time = fixedTime text
    not ok || time.Offset.Ticks = 72000000000L

[<ProveFails("returns false")>]
let wrongInstant text =
    let ok, time = fixedTime text
    not ok || time.UtcTicks = 631167627060000001L

[<ProveFails("returns false")>]
let wrongOffset text =
    let ok, time = fixedTime text
    not ok || time.Offset.Ticks = 0L

// Folding a literal replacement must not leave the parser free to invent a date.
let parseLiteral (stamp: string) =
    DateTimeOffset.TryParseExact(stamp, "yyyy-MM-dd'T'HH:mm:sszzz", CultureInfo.InvariantCulture, DateTimeStyles.None)

[<Prove>]
let erasedLiteral () =
    let ok, value = parseLiteral (Regex.Replace("123", "[0-9]", ""))
    not ok && value.UtcTicks = 0L && value.Offset.Ticks = 0L

[<Prove>]
let literalTimestamp () =
    let ok, value = parseLiteral (Regex.Replace("2001-02-03T04:05:06+02:00!", "!$", ""))
    ok && value.UtcTicks = 631167627060000000L && value.Offset.Ticks = 72000000000L

[<ProveFails("returns false")>]
let wrongLiteralOffset () =
    let ok, value = parseLiteral (Regex.Replace("2001-02-03T04:05:06+02:00!", "!$", ""))
    not ok || value.Offset.Ticks = 0L
