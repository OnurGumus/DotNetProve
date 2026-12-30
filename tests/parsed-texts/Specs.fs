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

// Whitespace introduces a quantifier without a loop in the parser.
let isKept (sent: string) (kept: string option) : bool =
    match kept with
    | Some text -> String.Equals(text, sent)
    | None -> String.IsNullOrWhiteSpace sent

type Texts =
    { Note: string
      Planned: string; Packed: string; Loaded: string; Left: string
      Arrived: string; Unloaded: string; Checked: string; Closed: string }

type Times =
    { Note: string option
      Planned: DateTimeOffset option; Packed: DateTimeOffset option
      Loaded: DateTimeOffset option; Left: DateTimeOffset option
      Arrived: DateTimeOffset option; Unloaded: DateTimeOffset option
      Checked: DateTimeOffset option; Closed: DateTimeOffset option }

let checkFields checkNote (texts: Texts) (result: Result<Times, string>) : bool =
    match result with
    | Ok times ->
        (not checkNote || isKept texts.Note times.Note)
        && isTimeOf texts.Planned times.Planned
        && isTimeOf texts.Packed times.Packed
        && isTimeOf texts.Loaded times.Loaded
        && isTimeOf texts.Left times.Left
        && isTimeOf texts.Arrived times.Arrived
        && isTimeOf texts.Unloaded times.Unloaded
        && isTimeOf texts.Checked times.Checked
        && isTimeOf texts.Closed times.Closed
    | Error _ -> true

let readTimes (texts: Texts) : Result<Times, string> =
    Contract.Ensures(checkFields true texts (Contract.Result<Result<Times, string>>()))
    Ok { Note = (if String.IsNullOrWhiteSpace texts.Note then None else Some texts.Note)
         Planned = readTime texts.Planned; Packed = readTime texts.Packed
         Loaded = readTime texts.Loaded; Left = readTime texts.Left
         Arrived = readTime texts.Arrived; Unloaded = readTime texts.Unloaded
         Checked = readTime texts.Checked; Closed = readTime texts.Closed }

// Bit-blasting this many replaced texts exceeds the test's solver timeout.
let copyTimes (texts: Texts) : Result<Times, string> =
    Contract.Ensures(checkFields true texts (Contract.Result<Result<Times, string>>()))
    match readTimes texts with
    | Ok times ->
        Ok { Note = times.Note
             Planned = times.Planned; Packed = times.Packed
             Loaded = times.Loaded; Left = times.Left
             Arrived = times.Arrived; Unloaded = times.Unloaded
             Checked = times.Checked; Closed = times.Closed }
    | Error error -> Error error

// Check just the dates here to exercise the pass without a quantifier.
[<ProveFails("breaks its Ensures")>]
let swapped (texts: Texts) : Result<Times, string> =
    Contract.Ensures(checkFields false texts (Contract.Result<Result<Times, string>>()))
    Ok { Note = Some texts.Note
         Planned = readTime texts.Packed; Packed = readTime texts.Planned
         Loaded = readTime texts.Loaded; Left = readTime texts.Left
         Arrived = readTime texts.Arrived; Unloaded = readTime texts.Unloaded
         Checked = None; Closed = None }

// Both parses must succeed, so one valid timestamp cannot expose the swap.
let pairOf (texts: Texts) (result: Result<DateTimeOffset * DateTimeOffset, string>) =
    match result with
    | Ok (a, b) -> isTimeOf texts.Planned (Some a) && isTimeOf texts.Packed (Some b)
    | Error _ -> true

[<ProveFails("breaks its Ensures")>]
let swappedPair (texts: Texts) : Result<DateTimeOffset * DateTimeOffset, string> =
    Contract.Ensures(pairOf texts (Contract.Result<Result<DateTimeOffset * DateTimeOffset, string>>()))
    match readTime texts.Planned, readTime texts.Packed with
    | Some a, Some b -> Ok (b, a)
    | _ -> Error "not a time"

// Ten calls with two date formats each must leave room for a valid
// timestamp on the last call. They share one input, so the sample must
// be consistent across all the replacements.
let private parses (text: string) (pattern: string) (formats: string array) =
    let value = Regex.Replace(text, pattern, "")
    let ok, _ = DateTimeOffset.TryParseExact(value, formats, CultureInfo.InvariantCulture, DateTimeStyles.AssumeUniversal)
    ok

[<ProveFails("returns false")>]
let lastTimestamp (text: string) =
    Prove.Assume(not (isNull text))
    let offset = "yyyy-MM-dd'T'HH:mm:sszzz"
    let utc = "yyyy-MM-dd'T'HH:mm:ss'Z'"
    let fraction = "yyyy-MM-dd'T'HH:mm:ss.FFFFFFFzzz"
    let fractionUtc = "yyyy-MM-dd'T'HH:mm:ss.FFFFFFF'Z'"
    parses text "x0" [| offset; utc |] |> ignore
    parses text "x1" [| utc; offset |] |> ignore
    parses text "x2" [| fraction; utc |] |> ignore
    parses text "x3" [| utc; fraction |] |> ignore
    parses text "x4" [| offset; fractionUtc |] |> ignore
    parses text "x5" [| fractionUtc; offset |] |> ignore
    parses text "x6" [| fraction; fractionUtc |] |> ignore
    parses text "x7" [| fractionUtc; fraction |] |> ignore
    parses text "x8" [| offset; utc; fraction |] |> ignore
    parses text "x9" [| utc; offset; fraction |] |> ignore
    not (parses text "x10" [| offset |])
