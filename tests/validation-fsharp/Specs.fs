module Validation
open System
open System.Diagnostics.Contracts
open System.Globalization

[<Prove>]
let everyIndexIsSmaller (n: int) =
    n < 0 || n > 3 || (seq { 0 .. n - 1 } |> Seq.forall (fun i -> i < n))

[<Prove>]
let hasEnd (a: int) (b: int) =
    (seq { a .. b } |> Seq.exists (fun i -> i = b)) = (a <= b)

[<Prove>]
let category (c: char) =
    c <> 'a' || Char.GetUnicodeCategory c = UnicodeCategory.LowercaseLetter

[<Prove>]
let emptyTextHasNoRunes (s: string) =
    isNull s || s.Length > 0 || not (s.EnumerateRunes() |> Seq.exists (fun r -> r.Value = 0x200B))

[<Prove>]
let parses (s: string) =
    match DateTimeOffset.TryParseExact(s, "yyyy-MM-dd'T'HH:mm:sszzz", CultureInfo.InvariantCulture, DateTimeStyles.None) with
    | true, time -> time.UtcTicks >= 0L
    | _ -> true

[<Prove>]
let addOffset (a: DateTimeOffset) =
    a.UtcTicks > 3000000000000000000L || a + TimeSpan(10L) > a

[<Prove>]
let descendingStep () =
    seq { 5 .. -2 .. -1 } |> Seq.forall (fun i -> i % 2 <> 0)

[<Prove>]
let stopsBeforeDivision () =
    seq { -1 .. 1 } |> Seq.exists (fun i -> 10 / i < 0)

[<ProveFails("returns false")>]
let inclusiveEnd () =
    seq { Int32.MaxValue .. Int32.MaxValue } |> Seq.forall (fun i -> i < Int32.MaxValue)

[<Prove>]
let runePair () =
    "\U0001F600".EnumerateRunes() |> Seq.forall (fun r -> r.Value = 0x1F600)

[<Prove>]
let loneSurrogate () =
    "\uD800!".EnumerateRunes() |> Seq.exists (fun r -> r.Value = 0xFFFD)

[<ProveFails("returns false")>]
let missesZeroWidthSpace () =
    "\u200B".EnumerateRunes() |> Seq.forall (fun r -> r.Value <> 0x200B)

[<ProveFails("returns false")>]
let incorrectCategory (c: char) =
    c <> 'A' || Char.GetUnicodeCategory c = UnicodeCategory.LowercaseLetter

[<Prove>]
let indexText (s: string) =
    isNull s || (seq { 0 .. s.Length - 1 } |> Seq.forall (fun i -> i = 0 || s[i - 1] <= Char.MaxValue))

[<ProveFails("indexes a string out of range")>]
let oneTooMany (s: string) =
    Prove.Assume(not (isNull s) && s.Length = 0)
    seq { 0 .. s.Length } |> Seq.forall (fun i -> s[i] <= Char.MaxValue)

[<Prove>]
let subtractOffset (a: DateTimeOffset) =
    a.UtcTicks < TimeSpan.TicksPerDay || (a - TimeSpan(10L)).UtcTicks = a.UtcTicks - 10L

[<Prove>]
let addingMinutes (a: DateTimeOffset) =
    a.UtcTicks > 3000000000000000000L ||
    let later = a.AddMinutes 5.0
    later.Offset = a.Offset && (later - a).Ticks = 3000000000L

[<Prove>]
let localYear () =
    let t = DateTimeOffset(2000, 1, 1, 0, 0, 0, TimeSpan(1, 0, 0))
    t.Year = 2000 && (t - TimeSpan(1L)).Year = 1999 && t.Ticks > t.UtcTicks

[<Prove>]
let validYear (a: DateTimeOffset) = a.Year >= 1 && a.Year <= 9999

[<ProveFails("makes a date out of range")>]
let localOverflow () =
    let a = DateTimeOffset(1, 1, 1, 0, 0, 0, TimeSpan(-1, 0, 0))
    a - TimeSpan(1L) < a

[<ProveFails("makes a date out of range")>]
let utcOverflow () =
    let a = DateTimeOffset(1, 1, 1, 1, 0, 0, TimeSpan(1, 0, 0))
    a - TimeSpan(1L) < a

[<ProveFails("returns false")>]
let parserCanSucceed () =
    match DateTimeOffset.TryParseExact("2000-01-01T00:00:00+00:00", "yyyy-MM-dd'T'HH:mm:sszzz", CultureInfo.InvariantCulture, DateTimeStyles.None) with
    | true, _ -> false
    | _ -> true

[<Prove>]
let failedParseClearsResult (s: string) =
    let mutable t = DateTimeOffset.MaxValue
    DateTimeOffset.TryParseExact(s, "yyyy-MM-dd'T'HH:mm:sszzz", CultureInfo.InvariantCulture, DateTimeStyles.None, &t)
    || (t.UtcTicks = 0L && t.Offset = TimeSpan.Zero)

[<Prove>]
let steppedRange (step: int) =
    step = 0 || (seq { 0 .. step .. 42 } |> Seq.forall (fun i -> i >= 0 && i <= 42))

[<ProveFails("an integer range with zero step")>]
let zeroStep () =
    seq { 0 .. 0 .. 1 } |> Seq.forall (fun i -> i >= 0)

[<Prove>]
let nonemptyHasRune (s: string) =
    isNull s || s.Length = 0 || (s.EnumerateRunes() |> Seq.exists (fun r -> r.Value >= 0))

[<ProveFails("returns false")>]
let parserCanFail () =
    match DateTimeOffset.TryParseExact("bad", "yyyy-MM-dd'T'HH:mm:sszzz", CultureInfo.InvariantCulture, DateTimeStyles.None) with
    | true, _ -> true
    | _ -> false

[<Prove>]
let unchangedOffset (a: DateTimeOffset) =
    a.Ticks - a.UtcTicks = a.Offset.Ticks

[<ProveFails("returns false")>]
let utcDoesNotDetermineYear () =
    let midnight = DateTimeOffset(2000, 1, 1, 0, 0, 0, TimeSpan.Zero)
    let west = DateTimeOffset(1999, 12, 31, 23, 0, 0, TimeSpan(-1, 0, 0))
    midnight <> west || midnight.Year = west.Year

[<Prove>]
let ignoresTrailingLow () =
    "\U0001F600".EnumerateRunes() |> Seq.exists (fun r -> r.Value = 0x1F600)

[<Deterministic; ProveFails "different results for the same arguments">]
let inputOffset (d: DateTimeOffset) = d.Offset.Ticks

[<Deterministic>]
let inputInstant (d: DateTimeOffset) = d.Ticks - d.Offset.Ticks

[<Deterministic>]
let clockOffset () = DateTimeOffset.UtcNow.Offset.Ticks

[<ProveFails "returns false">]
let sameInstantDifferentOffsets (a: DateTimeOffset) (b: DateTimeOffset) =
    a <> b || a.Offset.Ticks = b.Offset.Ticks

let minimumOffset () =
    Contract.Ensures(Contract.Result<DateTimeOffset>().Offset = TimeSpan.Zero)
    DateTimeOffset.MinValue

let returnedOffset (a: DateTimeOffset) =
    Contract.Ensures(Contract.Result<DateTimeOffset>().Offset = a.Offset)
    a

[<ProveFails("breaks its Ensures")>]
let wrongOffset () =
    Contract.Ensures(Contract.Result<DateTimeOffset>().Offset = TimeSpan.Zero)
    DateTimeOffset(2000, 1, 1, 0, 0, 0, TimeSpan(1, 0, 0))

[<ProveFails("returns false")>]
let nonnegativeOffset (a: DateTimeOffset) = a.Offset.Ticks >= 0L

[<NoAlloc; ProveFails("allocates: creates an integer range")>]
let rangeAllocates n =
    seq { 1 .. n } |> Seq.forall (fun i -> i >= 1)

[<Prove>]
let validRune (r: System.Text.Rune) =
    r.Value >= 0 && r.Value <= 0x10FFFF && not (r.Value >= 0xD800 && r.Value <= 0xDFFF)

[<ProveFails("returns false")>]
let belowLastRune (r: System.Text.Rune) = r.Value < 0x10FFFF

[<ProveFails("returns false")>]
let neverAfterSurrogates (r: System.Text.Rune) = r.Value <> 0xE000

type Letter = { Rune: System.Text.Rune; Count: int }

[<Prove>]
let validRuneField (letter: Letter) = letter.Rune.Value <= 0x10FFFF

[<Prove>]
let validRuneItem (runes: System.Text.Rune[]) =
    isNull runes || runes.Length = 0 || runes[0].Value <= 0x10FFFF

let private parse (s: string) =
    match DateTimeOffset.TryParseExact(s, "yyyy-MM-dd'T'HH:mm:sszzz", CultureInfo.InvariantCulture, DateTimeStyles.None) with
    | true, time -> time
    | _ -> DateTimeOffset.MinValue

[<Deterministic>]
let parsedYear (s: string) = (parse s).Year

[<Prove>]
let equalTextsParseAlike (s: string) (t: string) =
    s <> t || (let a, b = parse s, parse t in a = b && a.Offset.Ticks = b.Offset.Ticks)

[<Prove>]
let copiedTextParsesAlike (s: string) =
    isNull s || s.Length < 25 || parse (s.Substring(0, 25)) = parse (s.Substring(0, 25))

[<Prove>]
let matchedLiteralParsesAlike (s: string) =
    s <> "2000-01-01T00:00:00+00:00" || parse s = parse "2000-01-01T00:00:00+00:00"

[<ProveFails("returns false")>]
let differentTextsCanDiffer () =
    parse "2000-01-01T00:00:00+00:00" = parse "2001-01-01T00:00:00+00:00"

// Each branch parses `s`. The second must still relate it to `t`.
[<Prove>]
let branchesParseAlike (first: bool) (s: string) (t: string) =
    if first then parse s = parse s
    else s <> t || parse s = parse t

[<ProveFails("returns false")>]
let zeroRuneItem (runes: System.Text.Rune[]) =
    Prove.Assume(not (isNull runes) && runes.Length = 1)
    Contract.ForAll(0, runes.Length, fun i -> runes[i].Value <> 0)

type Word = { Runes: System.Text.Rune[] }

[<ProveFails("returns false")>]
let zeroRuneInField (word: Word) =
    Prove.Assume(not (isNull word.Runes) && word.Runes.Length = 1)
    Contract.ForAll(0, word.Runes.Length, fun i -> word.Runes[i].Value <> 0)

// Each half of a pair is fine only beside the other.
let private isText (s: string) i =
    Xml.XmlConvert.IsXmlChar s[i] || (i > 0 && Xml.XmlConvert.IsXmlSurrogatePair(s[i], s[i - 1]))

let private scanPairs (s: string) =
    if seq { 0 .. s.Length - 1 } |> Seq.forall (fun i -> isText s i) then Ok s else Error "not text"

[<Prove>]
let pairScanKeepsText (s: string) =
    Prove.Assume(not (isNull s))
    match scanPairs s with
    | Ok t -> t = s
    | Error _ -> true

[<ProveFails("returns false")>]
let pairScanAcceptsText (s: string) =
    Prove.Assume(not (isNull s))
    match scanPairs s with
    | Ok t -> t.Length = 0
    | Error _ -> true
