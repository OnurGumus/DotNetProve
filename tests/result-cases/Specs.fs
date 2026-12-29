module Notes
open System.Diagnostics.Contracts

type Item = { Size: int; Long: int64 }

let longAbove (x: int64) (item: Item) = item.Long > x
let atLeast (x: int) (item: Item) = item.Size >= x

[<Prove>]
let longPartial (items: Item list) (x: int64) =
    List.exists (longAbove x) items = List.exists (longAbove x) items

[<Prove>]
let longLambda (items: Item list) (x: int64) =
    List.exists (fun item -> item.Long > x) items = List.exists (fun item -> item.Long > x) items

[<Prove>]
let intPartial (items: Item list) (x: int) =
    List.exists (atLeast x) items = List.exists (atLeast x) items

type Problem = { Field: string; Text: string }

[<Pure; Deterministic>]
let readText (text: string) : Result<string, string> =
    Contract.Requires(not (isNull text))
    if text.Length <= 100 then Ok(text.Trim()) else Error "long"

[<Pure; Deterministic>]
let readStrings (text: string) : Result<string, string list> =
    Contract.Requires(not (isNull text))
    if text.Length <= 100 then Ok(text.Trim()) else Error [ "long" ]

[<Pure; Deterministic>]
let readList (text: string) : Result<string, Problem list> =
    Contract.Requires(not (isNull text))
    if text.Length <= 100 then Ok(text.Trim()) else Error [ { Field = "note"; Text = "long" } ]

type Color = Red | Green
type Order = { Color: string; Size: string }

let readColor (text: string) : Result<Color, string> =
    match text with
    | "Red" -> Ok Red
    | "Green" -> Ok Green
    | _ -> Error "color"

let readSize (text: string) : Result<int, string> =
    match text with
    | "S" -> Ok 1
    | "L" -> Ok 2
    | _ -> Error "size"

let isFrom (order: Order) (result: Result<Color * int, string>) : bool =
    match result with
    | Ok(color, size) -> (color = Red) = (order.Color = "Red") && (size = 1) = (order.Size = "S")
    | Error text -> text <> ""

// The size is read from the wrong field, so no order is ever accepted.
let readOrder (order: Order) : Result<Color * int, string> =
    Contract.Ensures(isFrom order (Contract.Result<Result<Color * int, string>>()))
    match readColor order.Color with
    | Error e -> Error e
    | Ok color ->
        match readSize order.Color with
        | Ok size -> Ok(color, size)
        | Error e -> Error e

let correctOrder (order: Order) : Result<Color * int, string> =
    Contract.Ensures(isFrom order (Contract.Result<Result<Color * int, string>>()))
    match readColor order.Color with
    | Error e -> Error e
    | Ok color ->
        match readSize order.Size with
        | Ok size -> Ok(color, size)
        | Error e -> Error e

let absent (n: int) : int option =
    Contract.Ensures(match Contract.Result<int option>() with Some x -> x > 0 | None -> true)
    if n > 0 && n < 0 then Some n else None

let present (n: int) : int option =
    Contract.Ensures(match Contract.Result<int option>() with Some x -> x = n | None -> true)
    Some n

let sometimes (n: int) : int option =
    Contract.Ensures(match Contract.Result<int option>() with Some x -> x > 0 | None -> true)
    if n > 0 then Some n else None

[<ProveFails("returns false")>]
let wrongPartial (items: Item list) (x: int64) =
    not (List.exists (longAbove x) items)

let mutable variant = 0
let setVariant value = variant <- value

[<Deterministic; ProveFails "different results for the same arguments">]
let changingMessage () : Result<string, Problem list> =
    let text = if variant = 0 then "missing" else "invalid"
    Error [ { Field = "note"; Text = text } ]

[<Deterministic; ProveFails "different results for the same arguments">]
let changingLength () : Result<string, string list> =
    if variant = 0 then Error [] else Error [ "missing" ]

let accepted (n: int) : Result<int, string> =
    Contract.Ensures(match Contract.Result<Result<int, string>>() with Ok x -> x = n | Error _ -> true)
    Ok n

let aliasChoice (a: int[]) (b: int[]) : int option =
    Contract.Requires(not (isNull a) && not (isNull b) && a.Length > 0 && b.Length > 0)
    Contract.Ensures(match Contract.Result<int option>() with Some x -> x = 1 | None -> true)
    a[0] <- 0
    b[0] <- 1
    if a[0] = 1 then Some 1 else None

let guardedAlias (a: int[]) (b: int[]) : int option =
    Contract.Requires(not (isNull a) && not (isNull b) && a.Length > 0 && b.Length > 0)
    Contract.Ensures(a[0] = 1 || Option.isNone (Contract.Result<int option>()))
    a[0] <- 0
    b[0] <- 1
    if a[0] = 1 then Some 1 else None

let quantified (n: int) : int option =
    Contract.Requires((n = 1))
    Contract.Ensures(Contract.ForAll(0, n, fun i -> i < n && Option.isNone (Contract.Result<int option>())))
    None

// Both cases depend on a quantified check of UTF-16 code units.
let private isAllowed (text: string) i =
    let pairAt first =
        first >= 0 && first + 1 < text.Length && System.Xml.XmlConvert.IsXmlSurrogatePair(text[first + 1], text[first])
    System.Xml.XmlConvert.IsXmlChar(text[i]) || pairAt i || pairAt (i - 1)

let isKeptOrOne (text: string) (result: Result<string, Problem list>) =
    match result with
    | Ok kept -> kept = text
    | Error [ _ ] -> true
    | Error _ -> false

let readXmlField (field: string) (text: string) : Result<string, Problem list> =
    Contract.Requires(not (isNull field) && not (isNull text) && field.Length <= 100)
    Contract.Ensures(isKeptOrOne text (Contract.Result<Result<string, Problem list>>()))
    if seq { 0 .. text.Length - 1 } |> Seq.forall (isAllowed text) then
        Ok text
    else
        Error [ { Field = field; Text = $"{field} is not allowed" } ]

type Version = { Number: int }

// A record forwarded on one path and copied on the other. The text
// predicate is irrelevant to which record can supply the fields.
[<Deterministic>]
let matchedRecord (x: Version option) (text: string) =
    if variant = 0 || System.String.IsNullOrWhiteSpace text then x
    else
        match x with
        | None -> None
        | Some r -> Some { Number = r.Number }
