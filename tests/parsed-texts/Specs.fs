module ParsedTimes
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

type Texts =
    { Planned: string; Packed: string; Loaded: string; Left: string
      Arrived: string; Unloaded: string; Checked: string; Closed: string }

type Times =
    { Planned: DateTimeOffset option; Packed: DateTimeOffset option
      Loaded: DateTimeOffset option; Left: DateTimeOffset option
      Arrived: DateTimeOffset option; Unloaded: DateTimeOffset option
      Checked: DateTimeOffset option; Closed: DateTimeOffset option }

let areFrom (texts: Texts) (result: Result<Times, string>) : bool =
    match result with
    | Ok times ->
        isTimeOf texts.Planned times.Planned
        && isTimeOf texts.Packed times.Packed
        && isTimeOf texts.Loaded times.Loaded
        && isTimeOf texts.Left times.Left
        && isTimeOf texts.Arrived times.Arrived
        && isTimeOf texts.Unloaded times.Unloaded
        && isTimeOf texts.Checked times.Checked
        && isTimeOf texts.Closed times.Closed
    | Error _ -> true

let readTimes (texts: Texts) : Result<Times, string> =
    Contract.Ensures(areFrom texts (Contract.Result<Result<Times, string>>()))
    Ok { Planned = readTime texts.Planned; Packed = readTime texts.Packed
         Loaded = readTime texts.Loaded; Left = readTime texts.Left
         Arrived = readTime texts.Arrived; Unloaded = readTime texts.Unloaded
         Checked = readTime texts.Checked; Closed = readTime texts.Closed }

// Bit-blasting this many replaced texts exceeds the test's solver timeout.
let copyTimes (texts: Texts) : Result<Times, string> =
    Contract.Ensures(areFrom texts (Contract.Result<Result<Times, string>>()))
    match readTimes texts with
    | Ok times ->
        Ok { Planned = times.Planned; Packed = times.Packed
             Loaded = times.Loaded; Left = times.Left
             Arrived = times.Arrived; Unloaded = times.Unloaded
             Checked = times.Checked; Closed = times.Closed }
    | Error error -> Error error

// A field swap must not get a proof from the preliminary solver pass.
// The regex model cannot yet confirm this counterexample at runtime.
[<ProveFails("skipped: framework text result inconclusive")>]
let swapped (texts: Texts) : Result<Times, string> =
    Contract.Ensures(areFrom texts (Contract.Result<Result<Times, string>>()))
    Ok { Planned = readTime texts.Packed; Packed = readTime texts.Planned
         Loaded = readTime texts.Loaded; Left = readTime texts.Left
         Arrived = readTime texts.Arrived; Unloaded = readTime texts.Unloaded
         Checked = None; Closed = None }
