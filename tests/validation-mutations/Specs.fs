module ValidationMutations

open System
open System.Text
open System.Buffers.Text
open System.Diagnostics.Contracts
open System.Globalization

module Issue421 =
    let explicitLength (text: string) : int =
        Contract.Ensures(Contract.Result<int>() = text.Length)
        let span = text.AsSpan()
        span.Length

    let implicitLength (text: string) : int =
        Contract.Ensures(Contract.Result<int>() = text.Length)
        let span: ReadOnlySpan<char> = String.op_Implicit text
        span.Length

    let tokenOrNone (text: string) : string option =
        Contract.Ensures(match Contract.Result<string option>() with Some kept -> kept = text | None -> true)
        if Base64Url.IsValid text then Some text else None

    [<Prove>]
    let emptySpan () =
        let span : ReadOnlySpan<char> = String.op_Implicit null
        span.Length = 0 && Base64Url.IsValid span

    [<Prove>]
    let sameValidity (a: string) (b: string) =
        a <> b || Base64Url.IsValid a = Base64Url.IsValid(b.AsSpan())

    [<Prove>]
    let literalValidity (a: string) =
        a <> "SGk" || Base64Url.IsValid a = Base64Url.IsValid "SGk"

    [<Prove>]
    let readToken (text: string) =
        if Base64Url.IsValid text then
            let data = Base64Url.DecodeFromChars(text.AsSpan())
            let value = Encoding.UTF8.GetString data
            data.Length <= text.Length && value.Length <= data.Length
        else true

    [<Prove>]
    let decodedLength (bytes: byte[]) =
        let value = Encoding.UTF8.GetString bytes
        value.Length <= bytes.Length

    [<Prove>]
    let literalToken () =
        let bytes = Base64Url.DecodeFromChars "SGk"
        Base64Url.IsValid "SGk" && not (Base64Url.IsValid "!") &&
            bytes.Length = 2 && bytes[0] = 72uy && bytes[1] = 105uy && Encoding.UTF8.GetString bytes = "Hi"

    [<MustThrow(typeof<FormatException>)>]
    let invalidToken () = Base64Url.DecodeFromChars "!"

    [<MustThrow(typeof<ArgumentNullException>)>]
    let nullBytes () = Encoding.UTF8.GetString (Unchecked.defaultof<byte[]>)

    [<ProveFails("returns false")>]
    let wrongTextLength (bytes: byte[]) =
        Prove.Assume(bytes.Length <= 10)
        (Encoding.UTF8.GetString bytes).Length = bytes.Length

    [<ProveFails("invalid text")>]
    let unguarded (text: string) =
        (Base64Url.DecodeFromChars text).Length <= text.Length

    [<ProveFails("returns false")>]
    let wrongDecodedLength (text: string) =
        not (Base64Url.IsValid text) || (Base64Url.DecodeFromChars text).Length = text.Length

    [<Prove>]
    let eightCharToken (text: string) =
        Contract.Requires(text.Length = 8)
        not (Base64Url.IsValid text) || (Base64Url.DecodeFromChars text).Length <= text.Length

    [<Prove>]
    let eightBytes (bytes: byte[]) =
        Contract.Requires(bytes.Length = 8)
        (Encoding.UTF8.GetString bytes).Length <= bytes.Length

    [<Prove>]
    let shortDate (bytes: byte[]) =
        Prove.Assume(bytes.Length = 1)
        let text = Encoding.UTF8.GetString bytes
        let ok, _ = DateTimeOffset.TryParseExact(text, "yyyy-MM-dd'T'HH:mm:sszzz", CultureInfo.InvariantCulture, DateTimeStyles.None)
        not ok

    [<ProveFails("returns false")>]
    let neverDate (suffix: string) =
        Prove.Assume(suffix.Length <= 16)
        // The prefix encodes "2001-02-03T0". Keep the variable part short enough for replay.
        let token = "MjAwMS0wMi0wM1Qw" + suffix
        if Base64Url.IsValid token then
            let text = Encoding.UTF8.GetString(Base64Url.DecodeFromChars token)
            let ok, _ = DateTimeOffset.TryParseExact(text, "yyyy-MM-dd'T'HH:mm:ss'Z'", CultureInfo.InvariantCulture, DateTimeStyles.AssumeUniversal)
            not ok
        else true

    [<ProveFails("returns false")>]
    let tokenWithList (xs: int list) (text: string) =
        Prove.Assume(text.Length = 2)
        not (List.isEmpty xs) || not (Base64Url.IsValid text)

    [<ProveFails("returns false")>]
    let bytesWithList (xs: int list) (bytes: byte[]) =
        Prove.Assume(bytes.Length = 3)
        not (List.isEmpty xs) || (Encoding.UTF8.GetString bytes).Length = bytes.Length

module Issue422 =
    let isEarlierMinute (first: DateTimeOffset) (second: DateTimeOffset) =
        first.UtcTicks / TimeSpan.TicksPerMinute < second.UtcTicks / TimeSpan.TicksPerMinute

    let ordered (first: DateTimeOffset) (second: DateTimeOffset) : Result<DateTimeOffset, string> =
        if isEarlierMinute first second then Ok first else Error "not in order"

    [<Prove>]
    let okOnlyWhenOrdered (first: DateTimeOffset) (second: DateTimeOffset) =
        match ordered first second with
        | Ok a -> a = first && isEarlierMinute first second
        | Error _ -> not (isEarlierMinute first second)

module Issue423 =
    let private isHidden (rune: Rune) =
        match Rune.GetUnicodeCategory rune with
        | UnicodeCategory.Control
        | UnicodeCategory.Format -> true
        | _ -> false

    let keeps (text: string) (result: Result<string, string>) =
        match result with
        | Ok kept -> kept = text
        | Error error -> error <> ""

    let withoutHidden (text: string) : Result<string, string> =
        Contract.Ensures(keeps text (Contract.Result<Result<string, string>>()))
        if Seq.exists isHidden (text.EnumerateRunes()) then Error "hidden" else Ok text

    let nonempty (text: string) : Result<string, string> =
        Contract.Requires(text.Length > 0)
        Contract.Ensures(keeps text (Contract.Result<Result<string, string>>()))
        if Seq.exists isHidden (text.EnumerateRunes()) then Error "hidden" else Ok text

module Issue424 =
    open FsToolkit.ErrorHandling

    type Problem = { Field: string; Message: string }
    type Name = { First: string; Last: string }

    let isShort (limit: int) (text: string) (result: Result<string, Problem list>) =
        match result with
        | Ok kept -> kept = text && text.Length <= limit
        | Error [ _ ] -> true
        | Error _ -> false

    let fieldValue (limit: int) (field: string) (text: string) : Result<string, Problem list> =
        Contract.Ensures(isShort limit text (Contract.Result<Result<string, Problem list>>()))
        if text.Length <= limit then Ok text else Error [ { Field = field; Message = "is too long" } ]

    let isNameOf (name: Name) (result: Result<Name, Problem list>) =
        match result with
        | Ok read -> read.First = name.First && read.Last = name.Last && name.First.Length <= 50
        | Error problems -> List.length problems <= 2

    let readName (name: Name) : Result<Name, Problem list> =
        Contract.Ensures(isNameOf name (Contract.Result<Result<Name, Problem list>>()))
        validation {
            let! first = fieldValue 50 "first" name.First
            and! last = fieldValue 50 "last" name.Last
            return { First = first; Last = last }
        }

module Issue425 =
    let isWeekend (day: int) : bool =
        match day with
        | 0 -> true
        | 1 | 2 | 3 | 4 | 5 -> false
        | 6 -> true
        | _ -> false

    [<Prove>]
    let onlyTwoDaysAreWeekend (day: int) = isWeekend day = (day = 0 || day = 6)

    let shifted (day: int) =
        match day with
        | 1 | 7 -> true
        | 2 | 3 | 4 | 5 | 6 -> false
        | _ -> false

    [<Prove>]
    let shiftedDays (day: int) = shifted day = (day = 1 || day = 7)

module Issue426 =
    type Parts = { A: string; B: string }

    let isKept (text: string) (result: Result<string, string>) =
        match result with
        | Ok kept -> kept = text && kept <> ""
        | Error error -> error <> ""

    let fitsEscaped (result: Result<string, string>) =
        match result with
        | Ok text -> (Uri.EscapeDataString text).Length <= 100
        | Error _ -> true

    let filled (text: string) : Result<string, string> =
        Contract.Ensures(isKept text (Contract.Result<Result<string, string>>()))
        if text <> "" then Ok text else Error "is empty"

    let escaped (text: string) : Result<string, string> =
        Contract.Ensures(isKept text (Contract.Result<Result<string, string>>()))
        Contract.Ensures(fitsEscaped (Contract.Result<Result<string, string>>()))
        if text = "" || text.Length > 1000 then Error "has a wrong length"
        elif (Uri.EscapeDataString text).Length > 100 then Error "is too long"
        else Ok text

    let arePartsOf (a: string) (b: string) (result: Result<Parts, string>) =
        match result with
        | Ok parts -> parts.A = a && parts.B = b
        | Error error -> error <> ""

    // A and B are swapped.
    [<ProveFails("breaks its Ensures")>]
    let swapPlain (a: string) (b: string) : Result<Parts, string> =
        Contract.Ensures(arePartsOf a b (Contract.Result<Result<Parts, string>>()))
        match filled a, filled b with
        | Ok a, Ok b -> Ok { A = b; B = a }
        | Error error, _ | _, Error error -> Error error

    // The same mistake, but b is read by the function that promises the escaped length.
    [<ProveFails("breaks its Ensures")>]
    let swapEscaped (a: string) (b: string) : Result<Parts, string> =
        Contract.Ensures(arePartsOf a b (Contract.Result<Result<Parts, string>>()))
        match filled a, escaped b with
        | Ok a, Ok b -> Ok { A = b; B = a }
        | Error error, _ | _, Error error -> Error error
