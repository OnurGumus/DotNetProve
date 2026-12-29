module Notes
open System
open System.Diagnostics.Contracts
open System.Text.RegularExpressions

type Problem = { Field: string; Text: string }

let fits (result: Result<string, Problem list>) =
    match result with
    | Ok text -> text.Length <= 100
    | Error _ -> true

let listErrors (text: string) : Result<string, Problem list> =
    Contract.Requires(not (isNull text))
    Contract.Ensures(fits (Contract.Result<Result<string, Problem list>>()))
    if text.Length <= 100 then Ok text else Error [ { Field = "note"; Text = "long" } ]

let fail field text = Error [ { Field = field; Text = text } ]

let genericHelper (text: string) : Result<string, Problem list> =
    Contract.Requires(not (isNull text))
    Contract.Ensures(fits (Contract.Result<Result<string, Problem list>>()))
    if text.Length <= 100 then Ok text else fail "note" "long"

type Four = { A: DateTimeOffset option; B: DateTimeOffset }

let plainDate (a: DateTimeOffset option) (b: DateTimeOffset) (c: DateTimeOffset) : Four =
    Contract.Ensures(Contract.Result<Four>().B = b || true)
    { A = a; B = b }

let ordered (r: Result<int * int, string>) =
    match r with
    | Ok(x, y) -> x <= y
    | Error _ -> true

let pair (a: int) (b: int) : Result<int * int, string> =
    Contract.Ensures(ordered (Contract.Result<Result<int * int, string>>()))
    if a < b then Ok(a, b) else Error "order"

let inBounds (low: int) (high: int) (n: int) : bool = n >= low || n <= high

let isSmall (result: Result<int, string>) : bool =
    match result with
    | Ok n -> inBounds 0 100 n
    | Error _ -> true

let nested (n: int) : Result<int, string> =
    Contract.Ensures(isSmall (Contract.Result<Result<int, string>>()))
    if n >= 0 && n <= 100 then Ok n else Error "out"

let trimDigits (text: string) : string =
    Contract.Requires(not (isNull text) && text.Length <= 100)
    Contract.Ensures(not (isNull (Contract.Result<string>())))
    Regex.Replace(text, @"(\.[0-9]{7})[0-9]+", "$1")

type Mistake = { Field: string; Text: string }
type Plain = { Message: string; Target: string }
type Optional = { Message: string; Target: string option }
type Kind = A | B
type WithUnion = { Message: string; Kind: Kind }
type Report = { Status: int; Items: Plain list }

let private toPlain (m: Mistake) : Plain = { Message = m.Text; Target = m.Field }
let private toOptional (m: Mistake) : Optional = { Message = m.Text; Target = Some m.Field }
let private toUnion (m: Mistake) : WithUnion = { Message = m.Text; Kind = B }

let optional (items: Mistake list) : Optional list =
    Contract.Ensures(List.length (Contract.Result<Optional list>()) = List.length items)
    List.map toOptional items

let union (items: Mistake list) : WithUnion list =
    Contract.Ensures(List.length (Contract.Result<WithUnion list>()) = List.length items)
    List.map toUnion items

let report (items: Mistake list) : Report =
    Contract.Ensures((let r = Contract.Result<Report>() in r.Status = 422 && List.length r.Items = List.length items))
    items |> List.map toPlain |> fun items -> { Status = 422; Items = items }

let generic5 (result: Result<'a, string list>) : bool =
    match result with
    | Ok _ -> true
    | Error e -> List.length e <= 5

let viaGeneric (n: int) : Result<int, string list> =
    Contract.Ensures(generic5 (Contract.Result<Result<int, string list>>()))
    if n > 0 then Ok n else Error [ "low" ]

let noTimeout (text: string) =
    Contract.Requires(not (isNull text))
    Contract.Ensures((Contract.Result<string>()).Length <= text.Length)
    Regex.Replace(text, @"(\.[0-9]{7})[0-9]+", "$1", RegexOptions.None, Regex.InfiniteMatchTimeout)

let lookahead (text: string) =
    Contract.Requires(not (isNull text))
    Contract.Ensures(not (isNull (Contract.Result<string>())))
    Regex.Replace(text, @"(?=(.))", "$1", RegexOptions.None, Regex.InfiniteMatchTimeout)

let insensitive (text: string) =
    Contract.Requires(not (isNull text))
    Contract.Ensures(not (isNull (Contract.Result<string>())))
    Regex.Replace(text, "(?i)a", "", RegexOptions.None, Regex.InfiniteMatchTimeout)

let noEdit (x: int) =
    Contract.Ensures(Contract.Result<int>() = x)
    x

let implies (sent: string) (picked: string option) =
    match picked with Some x -> x = sent | None -> true

let keep (sent: string) : string option =
    Contract.Ensures(implies sent (Contract.Result<string option>()))
    if String.IsNullOrWhiteSpace sent then None else Some sent

[<ProveFails("breaks its Ensures")>]
let lost (items: Mistake list) : Report =
    Contract.Ensures(List.length (Contract.Result<Report>()).Items = List.length items)
    { Status = 422; Items = [] }

let disabled (text: string) =
    Contract.Requires(not (isNull text))
    Contract.Ensures((Contract.Result<string>()).Length <= text.Length)
    Regex.Replace(text, "(?-i)a", "", RegexOptions.None, Regex.InfiniteMatchTimeout)

let outer (r: Result<'a,string list>) = generic5 r

let nestedGeneric (n: int) : Result<int, string list> =
    Contract.Ensures(outer (Contract.Result<Result<int, string list>>()))
    if n > 0 then Ok n else Error [ "low" ]

let nullPair (n: int) : Result<int * int, string> =
    Contract.Ensures(match Contract.Result<Result<int * int, string>>() with Ok _ -> true | Error _ -> false)
    Ok (if n > 0 then (1, 2) else Unchecked.defaultof<int * int>)
