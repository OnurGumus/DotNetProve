module Inputs
open System
open System.Diagnostics.Contracts
open System.Globalization
open System.Text
open System.Xml

type Color = Red | Green | Blue | Black
type Side = Left | Right
type Order = { Name: string; Side: Side option }

[<Prove>]
let orderInput (o: Order) = o.Name = o.Name

let pairOk (r: Result<string * int, string>) = match r with Ok(s, _) -> s <> "" | Error _ -> true
let pair (s: string) : Result<string * int, string> =
    Contract.Ensures(pairOk (Contract.Result<Result<string * int, string>>()))
    if s = "" then Error "empty" else Ok(s, 1)

let colorOk (r: Result<Color, string>) = match r with Ok c -> c <> Black | Error _ -> true
let color (s: string) : Result<Color, string> =
    Contract.Ensures(colorOk (Contract.Result<Result<Color, string>>()))
    if s = "red" then Ok Red else Error "unknown"

let sideOk (r: Result<Side option, string>) = match r with Ok _ -> true | Error e -> e <> ""
let side (s: string) : Result<Side option, string> =
    Contract.Ensures(sideOk (Contract.Result<Result<Side option, string>>()))
    if s = "left" then Ok(Some Left) else Error "unknown"

[<Prove>]
let xmlChars (s: string) =
    Prove.Assume(not (isNull s))
    (seq { 0 .. s.Length - 1 } |> Seq.forall (fun i -> XmlConvert.IsXmlChar s[i])) || s.Length > 0

[<Prove>]
let runeCategory (s: string) =
    Prove.Assume(not (isNull s))
    s.Length > 0 || not (s.EnumerateRunes() |> Seq.exists (fun r -> Rune.GetUnicodeCategory r = UnicodeCategory.Format))

[<Prove>]
let twoFormats (s: string) =
    match DateTimeOffset.TryParseExact(s, [| "yyyy-MM-dd'T'HH:mm:sszzz"; "yyyy-MM-dd'T'HH:mm:ss'Z'" |], CultureInfo.InvariantCulture, DateTimeStyles.AssumeUniversal) with
    | true, time -> time.UtcTicks >= 0L
    | _ -> true

[<Prove>]
let fraction (s: string) =
    match DateTimeOffset.TryParseExact(s, "yyyy-MM-dd'T'HH:mm:ss.FFFFFFFzzz", CultureInfo.InvariantCulture, DateTimeStyles.None) with
    | true, time -> time.UtcTicks >= 0L
    | _ -> true

[<Prove>]
let xmlChar (c: char) = c <> 'a' || XmlConvert.IsXmlChar c

[<Prove>]
let surrogatePair (low: char) (high: char) =
    not (XmlConvert.IsXmlSurrogatePair(low, high)) || (low >= '\uDC00' && high >= '\uD800')

[<Prove>]
let scalarCategory (r: Rune) =
    r.Value <> 0x200B || Rune.GetUnicodeCategory r = UnicodeCategory.Format

[<ProveFails("skipped: System.Xml.XmlConvert::IsNCNameChar")>]
let unread (s: string) =
    Prove.Assume(not (isNull s))
    seq { 0 .. s.Length - 1 } |> Seq.forall (fun i -> XmlConvert.IsNCNameChar s[i])

[<Prove>]
let xmlBoundaries () =
    XmlConvert.IsXmlChar '\t' && not (XmlConvert.IsXmlChar '\u0000')
    && XmlConvert.IsXmlChar '\uFFFD' && not (XmlConvert.IsXmlChar '\uFFFE')
    && not (XmlConvert.IsXmlChar '\uD800')
    && XmlConvert.IsXmlSurrogatePair('\uDC00', '\uDBFF')
    && not (XmlConvert.IsXmlSurrogatePair('\uDBFF', '\uDC00'))

[<Prove>]
let supplementary (r: Rune) =
    r.Value <> 0x1F600 || Rune.GetUnicodeCategory r = UnicodeCategory.OtherSymbol

[<ProveFails("returns false")>]
let invalidXml () = XmlConvert.IsXmlChar '\uFFFF'

[<ProveFails("breaks its Ensures")>]
let badPair () : Result<string * int, string> =
    Contract.Ensures(pairOk (Contract.Result<Result<string * int, string>>()))
    Ok("", 1)

[<ProveFails("breaks its Ensures")>]
let badColor () : Result<Color, string> =
    Contract.Ensures(colorOk (Contract.Result<Result<Color, string>>()))
    Ok Black

[<ProveFails("breaks its Ensures")>]
let badSide () : Result<Side option, string> =
    Contract.Ensures(sideOk (Contract.Result<Result<Side option, string>>()))
    Error ""

[<ProveFails("returns false")>]
let rightIsPossible (o: Order) =
    match o.Side with Some Right -> false | _ -> true

[<Prove>]
let pairCaller (s: string) = pairOk (pair s)

[<Prove>]
let colorCaller (s: string) = colorOk (color s)

[<Prove>]
let sideCaller (s: string) = sideOk (side s)

[<ProveFails("returns false")>]
let unspecifiedItem (s: string) =
    match pair s with Ok(_, n) -> n = 1 | Error _ -> true

[<Prove>]
let noFormatChange (s: string) =
    let parse () =
        DateTimeOffset.TryParseExact(s, [| "yyyy-MM-dd'T'HH:mm:ss.FFFFFFFzzz"; "yyyy-MM-dd'T'HH:mm:ss'Z'" |], CultureInfo.InvariantCulture, DateTimeStyles.AssumeUniversal)
    let first, a = parse ()
    let second, b = parse ()
    first = second && a.UtcTicks = b.UtcTicks

[<ProveFails("returns false")>]
let independentFormats () =
    let formats = [| "yyyy-MM-dd'T'HH:mm:sszzz" |]
    let text = "2026-01-01T00:00:00Z"
    let first, _ = DateTimeOffset.TryParseExact(text, formats, CultureInfo.InvariantCulture, DateTimeStyles.AssumeUniversal)
    formats[0] <- "yyyy-MM-dd'T'HH:mm:ss'Z'"
    let second, _ = DateTimeOffset.TryParseExact(text, formats, CultureInfo.InvariantCulture, DateTimeStyles.AssumeUniversal)
    first = second

[<ProveFails("skipped: TryParseExact")>]
let unknownFormats (s: string) (format: string) =
    let ok, _ = DateTimeOffset.TryParseExact(s, [| format |], CultureInfo.InvariantCulture, DateTimeStyles.None)
    ok || not ok
