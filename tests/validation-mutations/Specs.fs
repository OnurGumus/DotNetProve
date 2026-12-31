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

module Issue465 =
    let enc (text: string) : string = Base64Url.EncodeToString(Encoding.UTF8.GetBytes text)
    let dec (text: string) : string = Encoding.UTF8.GetString(Base64Url.DecodeFromChars text)

    type Id = { Name: string; Key: string }
    let encode (id: Id) = $"{enc id.Name}.{enc id.Key}"

    let rebuilt (token: string) : Id option =
        match token.Split '.' with
        | [| name; key |] when Base64Url.IsValid name && Base64Url.IsValid key ->
            match (dec name).Split '/' with
            | [| a; b |] ->
                let name = $"x/{Uri.EscapeDataString(Uri.UnescapeDataString a)}/{Uri.EscapeDataString(Uri.UnescapeDataString b)}"
                Some { Name = name; Key = dec key } |> Option.filter (fun id -> encode id = token)
            | _ -> None
        | _ -> None

    [<Prove>]
    let checkRebuilt (token: string) =
        Contract.Requires(not (isNull (token: string | null)) && token.Length <= 200)
        match rebuilt token with
        | Some id -> encode id = token
        | None -> true

    [<ProveFails("returns false")>]
    let differentKey (name: string) (key: string) (token: string) =
        Contract.Requires(name.Length <= 1 && key.Length <= 1)
        let id = { Name = name; Key = key }
        encode id <> token || encode { id with Key = name } = token

    [<ProveFails("returns false")>]
    let overwritten (name: string) (token: string) =
        if name.Length <> 1 then true
        else
            let data = Encoding.UTF8.GetBytes name
            let before = Base64Url.EncodeToString data + "."
            data[0] <- 0uy
            before <> token || Base64Url.EncodeToString data + "." = token

    [<ProveFails("returns false")>]
    let shorterSpan (name: string) (token: string) =
        if name.Length <> 2 then true
        else
            let data = Encoding.UTF8.GetBytes name
            let before = Base64Url.EncodeToString data + "."
            before <> token || Base64Url.EncodeToString(ReadOnlySpan<byte>(data, 0, 1)) + "." = token

module Issue466 =
    open FsToolkit.ErrorHandling

    let isPart (value: string) (result: Result<string, string list>) =
        match result with
        | Ok text -> text = value && text <> "" && text.Length <= 50
        | Error errors -> List.length errors = 1

    [<Pure>]
    let readPart (value: string) : Result<string, string list> =
        Contract.Ensures(isPart value (Contract.Result()))
        if value <> "" && value.Length <= 50 then Ok value else Error [ "bad" ]

    type Item = { Id: string; Key: string }

    [<Pure>]
    let readItem (a: string) (b: string) (key: string) =
        result {
            let! a = readPart (Uri.UnescapeDataString a)
            let! b = readPart (Uri.UnescapeDataString b)
            let! key = readPart key
            return { Id = $"item/{Uri.EscapeDataString a}/{Uri.EscapeDataString b}"; Key = key }
        }

    [<Prove>]
    let keyIsKept (a: string) (b: string) (key: string) =
        match readItem a b key with
        | Ok item -> item.Key = key
        | Error _ -> true

module Issue467 =
    let isPart limit (value: string) (result: Result<string, string list>) =
        match result with
        | Ok text -> text = value && text <> "" && text.Length <= limit
        | Error errors -> List.length errors = 1

    [<Pure>]
    let limited (limit: int) (value: string) : Result<string, string list> =
        Contract.Requires(limit >= 0 && limit <= 1000)
        Contract.Ensures(isPart limit value (Contract.Result()))
        if value <> "" && value.Length <= limit then Ok value else Error [ "bad" ]

    let isUpperOf (value: string) (result: Result<string, string list>) =
        match result with
        | Ok text -> text = value.ToUpperInvariant() && text <> "" && text.Length <= 50
        | Error errors -> List.length errors = 1

    [<Pure>]
    let upperPart (value: string) : Result<string, string list> =
        Contract.Ensures(isUpperOf value (Contract.Result()))
        limited 50 value |> Result.map (fun text -> text.ToUpperInvariant())

module Issue468 =
    open FsToolkit.ErrorHandling

    type Pair = { Kind: int; Key: string }

    let isPart (value: string | null) (result: Result<string, string list>) =
        match result with
        | Ok text -> String.Equals(text, value) && text.Length <= 50
        | Error errors -> List.length errors = 1

    [<Pure>]
    let pairPart (value: string | null) : Result<string, string list> =
        Contract.Ensures(isPart value (Contract.Result()))
        match value with
        | null -> Error [ "missing" ]
        | text when text.Length <= 50 -> Ok text
        | _ -> Error [ "long" ]

    let kind (value: string | null) : Result<int, string list> =
        match value with
        | "one" -> Ok 1
        | _ -> Error [ "unknown" ]

    let isPairOf (key: string | null) (result: Result<Pair, string list>) =
        match result with
        | Ok pair -> String.Equals(pair.Key, key)
        | Error errors -> List.length errors <= 2

    [<Pure>]
    let pair (kindText: string | null) (key: string | null) : Result<Pair, string list> =
        Contract.Ensures(isPairOf key (Contract.Result()))
        validation {
            let! kind = kind kindText
            and! key = pairPart key
            return { Kind = kind; Key = key }
        }

    [<MustThrow(typeof<NullReferenceException>)>]
    let readNullPair () =
        let pair: int * string = Unchecked.defaultof<_>
        fst pair

module Issue469 =
    open FsToolkit.ErrorHandling

    type Item = { Kind: int; Key: string; Place: string; Ref: string }
    type Problem = { Field: string; Message: string }

    let kind (field: string) (value: string | null) : Result<int, Problem list> =
        match value with
        | "one" -> Ok 1
        | _ -> Error [ { Field = field; Message = $"{field} is unknown." } ]

    let isItem (key: string | null) (result: Result<Item, Problem list>) =
        match result with
        | Ok item -> String.Equals(item.Key, key)
        | Error errors -> List.length errors <= 4

    let isText (value: string | null) (result: Result<string, Problem list>) =
        match result with
        | Ok text -> String.Equals(text, value) && text <> "" && text.Length <= 50 && (Uri.EscapeDataString text).Length <= 120
        | Error errors -> List.length errors = 1

    [<Pure>]
    let itemPart (field: string) (value: string | null) : Result<string, Problem list> =
        Contract.Requires(field.Length <= 100)
        Contract.Ensures(isText value (Contract.Result()))
        match value with
        | null -> Error [ { Field = field; Message = $"{field} is missing." } ]
        | text when text <> "" && text.Length <= 50 && (Uri.EscapeDataString text).Length <= 120 -> Ok text
        | _ -> Error [ { Field = field; Message = $"{field} is bad." } ]

    [<Pure>]
    let item (kindText: string | null) (key: string | null) (place: string | null) (reference: string | null) : Result<Item, Problem list> =
        Contract.Ensures(isItem key (Contract.Result()))
        validation {
            let! kind = kind "kind" kindText
            and! key = itemPart "key" key
            and! place = itemPart "place" place
            and! reference = itemPart "reference" reference
            return { Kind = kind; Key = key; Place = place; Ref = reference }
        }

module NullTuple =
    [<Prove; ProveFails("reads an item of a null pair")>]
    let wrongHandler () =
        try
            let pair: int * string = Unchecked.defaultof<_>
            fst pair = 0
        with :? ArgumentException -> true

module Issue476 =
    open Issue467

    let keeps (value: string) (result: Result<string, string list>) =
        match result with
        | Ok text -> text = value
        | Error errors -> List.length errors = 1

    [<Pure>]
    let noControls (value: string) : Result<string, string list> =
        Contract.Ensures(keeps value (Contract.Result()))
        if Seq.exists (fun rune -> Rune.GetUnicodeCategory rune = UnicodeCategory.Control) (value.EnumerateRunes()) then
            Error [ "control" ]
        else Ok value

    [<Pure>]
    let nested (limit: int) (value: string) : Result<string, string list> =
        Contract.Requires(limit >= 0 && limit <= 1000)
        Contract.Ensures(isPart limit value (Contract.Result()))
        limited limit value |> Result.bind noControls

    [<Pure>]
    let shortText (value: string) : Result<string, string list> =
        Contract.Ensures(isPart 50 value (Contract.Result()))
        nested 50 value

module Issue482 =
    open FsToolkit.ErrorHandling
    open Issue467
    open Issue476

    [<Pure>]
    let xmlOnly (value: string) : Result<string, string list> =
        Contract.Ensures(keeps value (Contract.Result()))
        if seq { 0 .. value.Length - 1 } |> Seq.forall (fun i -> Xml.XmlConvert.IsXmlChar value[i]) then Ok value else Error [ "xml" ]

    [<Pure>]
    let bothScans (limit: int) (value: string) : Result<string, string list> =
        Contract.Requires(limit >= 0 && limit <= 1000)
        Contract.Ensures(isPart limit value (Contract.Result()))
        limited limit value |> Result.bind xmlOnly |> Result.bind noControls

    [<Pure>]
    let upperScanned (value: string) : Result<string, string list> =
        Contract.Ensures(isUpperOf value (Contract.Result()))
        bothScans 50 value |> Result.map (fun text -> text.ToUpperInvariant())

    type Kept = { Name: string; Code: string; Note: string }

    let keepsAll (name: string) (code: string) (note: string) (result: Result<Kept, string list>) =
        match result with
        | Ok kept -> kept.Name = name && kept.Code = code && kept.Note = note
        | Error errors -> List.length errors <= 3

    [<Pure>]
    let readScanned (name: string) (code: string) (note: string) : Result<Kept, string list> =
        Contract.Ensures(keepsAll name code note (Contract.Result()))
        validation {
            let! name = bothScans 50 name
            and! code = bothScans 50 code
            and! note = bothScans 50 note
            return { Name = name; Code = code; Note = note }
        }
