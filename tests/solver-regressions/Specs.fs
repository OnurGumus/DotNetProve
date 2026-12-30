module Regressions

open System
open System.Diagnostics.Contracts
open FsToolkit.ErrorHandling

module Issue432 =
    type Acct(b: int64) =
        let mutable balance = b
        member _.Balance with get() = balance and set v = balance <- v

    let transfer (from: Acct) (to': Acct) (bank: Acct) (amount: int64) (fee: int64) : unit =
        Contract.Requires(not (isNull (box from)) && not (isNull (box to')) && not (isNull (box bank)))
        Contract.Requires(not (obj.ReferenceEquals(from, to')) && not (obj.ReferenceEquals(from, bank))
                          && not (obj.ReferenceEquals(to', bank)))
        Contract.Ensures((from.Balance + to'.Balance + bank.Balance = Contract.OldValue(from.Balance)
                          + Contract.OldValue(to'.Balance) + Contract.OldValue(bank.Balance)))
        from.Balance <- from.Balance - amount - fee
        to'.Balance <- to'.Balance + amount
        bank.Balance <- bank.Balance + fee

    let splitTransfer (from: Acct) (to': Acct) (bank: Acct) (amount: int64) (fee: int64) : unit =
        Contract.Requires(not (isNull (box from)) && not (isNull (box to')) && not (isNull (box bank)))
        Contract.Requires(not (obj.ReferenceEquals(from, to')) && not (obj.ReferenceEquals(from, bank))
                          && not (obj.ReferenceEquals(to', bank)))
        Contract.Ensures((from.Balance + to'.Balance + bank.Balance = Contract.OldValue(from.Balance)
                          + Contract.OldValue(to'.Balance) + Contract.OldValue(bank.Balance)))
        from.Balance <- from.Balance - amount
        from.Balance <- from.Balance - fee
        to'.Balance <- to'.Balance + amount
        bank.Balance <- bank.Balance + fee

    [<ProveFails("breaks its Ensures")>]
    let extraFee (from: Acct) (to': Acct) (bank: Acct) (amount: int64) (fee: int64) : unit =
        Contract.Requires(not (isNull (box from)) && not (isNull (box to')) && not (isNull (box bank)))
        Contract.Requires(not (obj.ReferenceEquals(from, to')) && not (obj.ReferenceEquals(from, bank))
                          && not (obj.ReferenceEquals(to', bank)))
        Contract.Ensures((from.Balance + to'.Balance + bank.Balance = Contract.OldValue(from.Balance)
                          + Contract.OldValue(to'.Balance) + Contract.OldValue(bank.Balance)))
        from.Balance <- from.Balance - amount - fee
        to'.Balance <- to'.Balance + amount
        bank.Balance <- bank.Balance + fee + 1L

module Issue435 =
    type Problem = { Field: string; Message: string }

    let isEarlierMinute (first: DateTimeOffset) (second: DateTimeOffset) =
        first.UtcTicks / TimeSpan.TicksPerMinute < second.UtcTicks / TimeSpan.TicksPerMinute

    let ordered (field: string) (first: DateTimeOffset) (second: DateTimeOffset) : Result<DateTimeOffset, Problem list> =
        if isEarlierMinute first second then Ok first
        else Error [ { Field = field; Message = $"{field} must be in a later minute." } ]

    [<Prove>]
    let okOnlyWhenOrdered (first: DateTimeOffset) (second: DateTimeOffset) =
        match ordered "second" first second with
        | Ok a -> a = first && isEarlierMinute first second
        | Error _ -> not (isEarlierMinute first second)

    let isInOrder first second (result: Result<DateTimeOffset, Problem list>) =
        match result with
        | Ok a -> a = first && isEarlierMinute first second
        | Error _ -> not (isEarlierMinute first second)

    let orderedBounded (field: string) (first: DateTimeOffset) (second: DateTimeOffset) : Result<DateTimeOffset, Problem list> =
        Contract.Requires(field.Length <= 100)
        Contract.Ensures(isInOrder first second (Contract.Result<Result<DateTimeOffset, Problem list>>()))
        if isEarlierMinute first second then Ok first
        else Error [ { Field = field; Message = $"{field} must be in a later minute." } ]

module Issue436 =
    let hasMessage (result: Result<DateTimeOffset, string>) =
        match result with
        | Ok _ -> true
        | Error error -> error <> ""

    let isUpTo (limit: DateTimeOffset) (result: Result<DateTimeOffset, string>) =
        match result with
        | Ok time -> time.UtcTicks <= limit.UtcTicks
        | Error _ -> true

    // Known to its callers only by its promise.
    let known (time: DateTimeOffset) : Result<DateTimeOffset, string> =
        Contract.Ensures(hasMessage (Contract.Result<Result<DateTimeOffset, string>>()))
        if time.Year >= 2000 then Ok time else Error "too old"

    let upTo (limit: DateTimeOffset) (time: DateTimeOffset) : Result<DateTimeOffset, string> =
        Contract.Ensures(isUpTo limit (Contract.Result<Result<DateTimeOffset, string>>()))
        match known time with
        | Ok time -> if time.UtcTicks <= limit.UtcTicks then Ok time else Error "too late"
        | Error error -> Error error

    [<ProveFails("breaks its Ensures")>]
    let reversedLimit (limit: DateTimeOffset) (time: DateTimeOffset) : Result<DateTimeOffset, string> =
        Contract.Ensures(isUpTo limit (Contract.Result<Result<DateTimeOffset, string>>()))
        match known time with
        | Ok time -> if time.UtcTicks > limit.UtcTicks then Ok time else Error "too late"
        | Error error -> Error error

module Issue437 =
    let keeps (text: string) (result: Result<string, string>) =
        match result with
        | Ok kept -> kept = text
        | Error error -> error <> ""

    // A character is fine by itself, or as either half of a surrogate pair.
    let isFineAt (text: string) (index: int) =
        let pairStartsAt first =
            first >= 0 && first + 1 < text.Length && Char.IsSurrogatePair(text[first], text[first + 1])
        not (Char.IsSurrogate text[index]) || pairStartsAt index || pairStartsAt (index - 1)

    let wellFormed (text: string) : Result<string, string> =
        Contract.Ensures(keeps text (Contract.Result<Result<string, string>>()))
        if seq { 0 .. text.Length - 1 } |> Seq.forall (isFineAt text) then Ok text else Error "has half a pair"

module Issue438 =
    type Notes = { First: string; Last: string }

    let isKept (text: string) (result: Result<string, string list>) =
        match result with
        | Ok kept -> kept = text
        | Error problems -> problems.Length = 1

    let plain (limit: int) (text: string) : Result<string, string list> =
        Contract.Requires(limit >= 0 && limit <= 1000)
        Contract.Ensures(isKept text (Contract.Result<Result<string, string list>>()))
        if text.Length > limit then Error [ "too long" ]
        elif seq { 0 .. text.Length - 1 } |> Seq.forall (fun i -> text[i] >= ' ') then Ok text
        else Error [ "bad character" ]

    let areNotes (first: string) (last: string) (result: Result<Notes, string list>) =
        match result with
        | Ok notes -> notes.First = first && notes.Last = last
        | Error problems -> List.length problems <= 5

    let readNotes (first: string) (last: string) : Result<Notes, string list> =
        Contract.Ensures(areNotes first last (Contract.Result<Result<Notes, string list>>()))
        validation {
            let! a = plain 50 first
            and! b = plain 100 last
            return { First = a; Last = b }
        }

module Issue439 =
    let isKept (text: string) (result: Result<string, string list>) =
        match result with
        | Ok kept -> kept = text
        | Error problems -> problems.Length = 1

    let visible (field: string) (text: string) : Result<string, string list> =
        Contract.Requires(field.Length <= 20)
        Contract.Ensures(isKept text (Contract.Result<Result<string, string list>>()))
        if seq { 0 .. text.Length - 1 } |> Seq.forall (fun i -> text[i] >= ' ') then Ok text
        else Error [ $"{field} has a bad character." ]

    let noComma (field: string) (text: string) : Result<string, string list> =
        Contract.Requires(field.Length <= 20)
        Contract.Ensures(isKept text (Contract.Result<Result<string, string list>>()))
        if seq { 0 .. text.Length - 1 } |> Seq.forall (fun i -> text[i] <> ',') then Ok text
        else Error [ $"{field} has a bad character." ]

    let noSemicolon (field: string) (text: string) : Result<string, string list> =
        Contract.Requires(field.Length <= 20)
        Contract.Ensures(isKept text (Contract.Result<Result<string, string list>>()))
        if seq { 0 .. text.Length - 1 } |> Seq.forall (fun i -> text[i] <> ';') then Ok text
        else Error [ $"{field} has a bad character." ]

    let check (field: string) (text: string) : Result<string, string list> =
        Contract.Requires(field.Length <= 20)
        Contract.Ensures(isKept text (Contract.Result<Result<string, string list>>()))
        visible field text |> Result.bind (noComma field) |> Result.bind (noSemicolon field)

    type Row = { F0: string; F1: string; F2: string; F3: string }

    let isRow (row: Row) (result: Result<Row, string list>) =
        match result with
        | Ok read -> read.F0 = row.F0 && read.F1 = row.F1 && read.F2 = row.F2 && read.F3 = row.F3
        | Error _ -> true

    let readRow (row: Row) : Result<Row, string list> =
        Contract.Ensures(isRow row (Contract.Result<Result<Row, string list>>()))
        validation {
            let! f0 = check "F0" row.F0
            and! f1 = check "F1" row.F1
            and! f2 = check "F2" row.F2
            and! f3 = check "F3" row.F3
            return { F0 = f0; F1 = f1; F2 = f2; F3 = f3 }
        }

module ComparisonWitness =
    // Both bodies fail on empty input. Changing the length threshold
    // distinguishes their results only on inputs longer than two.
    let uniform (text: string) =
        let first = text[0]
        if text.Length > 3 then
            seq { 0 .. text.Length - 1 } |> Seq.forall (fun i -> text[i] = first)
        else true

    [<Prove>]
    let repeatedIsUniform () = uniform "xxxxx"

module Issue442 =
    type Color = Red | Blue

    let name color =
        match color with
        | Red -> "red"
        | Blue -> "blue"

    let label (color: Color) (first: string) (last: string) : string =
        Contract.Requires(first.Length <= 100 && last.Length <= 100)
        Contract.Ensures(Contract.Result<string>().EndsWith(last, StringComparison.Ordinal))
        $"x/{name color}/{first}/{last}"

    let nestedLabel (first: string) (last: string) : string =
        Contract.Requires(first.Length <= 100 && last.Length <= 100)
        Contract.Ensures(Contract.Result<string>().EndsWith(last, StringComparison.Ordinal))
        $"""outer/{$"inner/{first}/{last}!"}/{first}/{last}"""

module Issue443 =
    open System.Xml

    let keeps (text: string) (result: Result<string, string>) =
        match result with
        | Ok kept -> kept = text
        | Error error -> error <> ""

    let isFineAt (text: string) (index: int) =
        let pairStartsAt first =
            first >= 0
            && first + 1 < text.Length
            && XmlConvert.IsXmlSurrogatePair(text[first + 1], text[first])
        XmlConvert.IsXmlChar(text[index]) || pairStartsAt index || pairStartsAt (index - 1)

    let xmlOnly (field: string) (text: string) : Result<string, string> =
        Contract.Requires(field.Length <= 100)
        Contract.Ensures(keeps text (Contract.Result<Result<string, string>>()))
        if seq { 0 .. text.Length - 1 } |> Seq.forall (isFineAt text) then Ok text
        else Error $"{field} has a bad character"

    type Problem = { Field: string; Message: string }

    let keptRecord (text: string) (result: Result<string, Problem>) =
        match result with
        | Ok kept -> kept = text
        | Error problem -> problem.Message <> ""

    let xmlRecord (field: string) (text: string) : Result<string, Problem> =
        Contract.Requires(field.Length <= 100)
        Contract.Ensures(keptRecord text (Contract.Result<Result<string, Problem>>()))
        if seq { 0 .. text.Length - 1 } |> Seq.forall (isFineAt text) then Ok text
        else Error { Field = field; Message = $"{field} has a bad character" }

module Issue444 =
    open Issue439

    let direct (a: string) (b: string) : Result<string, string list> =
        check "a" a |> Result.bind (fun kept -> check "b" b |> Result.map (fun _ -> kept))

    [<Prove>]
    let keepsDirect (a: string) (b: string) =
        match direct a b with
        | Ok kept -> kept = a
        | Error _ -> true

    let one (a: string) (b: string) : Result<string, string list> = check "a" a

    [<NoCompilerInlining>]
    let suffix (s: string) = s.Substring(0)

    let readSuffix (s: string) = suffix s

    [<NoCompilerInlining>]
    let accepts (s: string) =
        try
            s.Equals("a") |> ignore
            true
        with :? NullReferenceException -> true

    let readAccepted (s: string) = accepts s

    // The original has already failed on the only branch with a null edit.
    [<NoCompilerInlining>]
    let size (s: string) = s.Length

    let sharedFailure (s: string) =
        if s.Length = 0 then int s[0] + size s else 0

    [<Prove>]
    let nonemptySafe () = sharedFailure "x" = 0

module Issue445 =
    open System.Globalization

    type Problem = { Field: string; Message: string }

    let tryRead (text: string) : DateTimeOffset option =
        let formats = [| "yyyy-MM-dd'T'HH:mm:ss.FFFFFFFzzz"; "yyyy-MM-dd'T'HH:mm:ss.FFFFFFF'Z'" |]
        match DateTimeOffset.TryParseExact(text, formats, CultureInfo.InvariantCulture, DateTimeStyles.AssumeUniversal) with
        | true, time -> Some time
        | _ -> None

    let isFrom (text: string | null) (time: DateTimeOffset) =
        match text with
        | null -> false
        | text ->
            match tryRead text with
            | Some read -> read.UtcTicks = time.UtcTicks
            | None -> false

    let isRead (text: string | null) (result: Result<DateTimeOffset, Problem list>) =
        match result with
        | Ok time -> isFrom text time
        | Error problems -> List.length problems = 1

    let isReadOrBlank (limit: DateTimeOffset) (text: string | null) (result: Result<DateTimeOffset option, Problem list>) =
        match result with
        | Ok None -> String.IsNullOrWhiteSpace text
        | Ok(Some time) -> not (String.IsNullOrWhiteSpace text) && time.UtcTicks <= limit.UtcTicks + 5L * TimeSpan.TicksPerMinute && isFrom text time
        | Error problems -> not (String.IsNullOrWhiteSpace text) && List.length problems = 1

    let read (field: string) (text: string) : Result<DateTimeOffset, Problem list> =
        Contract.Requires(field.Length <= 100)
        Contract.Ensures(isRead text (Contract.Result<Result<DateTimeOffset, Problem list>>()))
        match tryRead text with
        | Some time ->
            if time >= DateTimeOffset(2000, 1, 1, 0, 0, 0, TimeSpan.Zero)
            then Ok time
            else Error [ { Field = field; Message = $"{field} is too early." } ]
        | None -> Error [ { Field = field; Message = $"{field} is not a time." } ]

    let notAfter (limit: DateTimeOffset) (field: string) (time: DateTimeOffset) : Result<DateTimeOffset, Problem list> =
        if not (time - limit > TimeSpan(0, 5, 0)) then Ok time else Error [ { Field = field; Message = $"{field} is too late." } ]

    let blankAndLimit (limit: DateTimeOffset) (field: string) (text: string | null) : Result<DateTimeOffset option, Problem list> =
        Contract.Requires(field.Length <= 100)
        Contract.Ensures(isReadOrBlank limit text (Contract.Result<Result<DateTimeOffset option, Problem list>>()))
        match text with
        | NonNull text when not (String.IsNullOrWhiteSpace text) ->
            read field text |> Result.bind (notAfter limit field) |> Result.map Some
        | _ -> Ok None
