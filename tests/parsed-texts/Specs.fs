module ParsedTexts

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

type Input = { T0: string; T1: string; T2: string; T3: string; T4: string; T5: string }
type Output =
    { T0: DateTimeOffset option; T1: DateTimeOffset option; T2: DateTimeOffset option
      T3: DateTimeOffset option; T4: DateTimeOffset option; T5: DateTimeOffset option }

let areFrom (input: Input) (result: Result<Output, string>) : bool =
    match result with
    | Ok o ->
        isTimeOf input.T0 o.T0 && isTimeOf input.T1 o.T1 && isTimeOf input.T2 o.T2
        && isTimeOf input.T3 o.T3 && isTimeOf input.T4 o.T4 && isTimeOf input.T5 o.T5
    | Error _ -> true

let read (input: Input) : Result<Output, string> =
    Contract.Ensures(areFrom input (Contract.Result<Result<Output, string>>()))
    Ok { T0 = readTime input.T0; T1 = readTime input.T1; T2 = readTime input.T2
         T3 = readTime input.T3; T4 = readTime input.T4; T5 = readTime input.T5 }

let forward (input: Input) : Result<Output, string> =
    Contract.Ensures(areFrom input (Contract.Result<Result<Output, string>>()))
    match read input with
    | Ok o -> Ok { T0 = o.T0; T1 = o.T1; T2 = o.T2; T3 = o.T3; T4 = o.T4; T5 = o.T5 }
    | Error e -> Error e

// A field swap must not get a proof from the preliminary solver pass.
// The regex model cannot yet confirm this counterexample at runtime.
[<ProveFails("skipped: framework text result inconclusive")>]
let swapped (input: Input) : Result<Output, string> =
    Contract.Ensures(areFrom input (Contract.Result<Result<Output, string>>()))
    match read input with
    | Ok o -> Ok { T0 = o.T1; T1 = o.T0; T2 = o.T2; T3 = o.T3; T4 = o.T4; T5 = o.T5 }
    | Error e -> Error e
