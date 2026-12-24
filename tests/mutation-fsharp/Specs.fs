module Rules

[<NoCompilerInlining>]
let eligible (income: decimal) = income <= 10000m

[<Prove>]
let rejectsHighIncome (income: decimal) =
    income <= 10000m || not (eligible income)

[<NoCompilerInlining>]
let exact (income: decimal) = income <= 10000m

[<Prove>]
let cutoff (income: decimal) =
    exact income = (income <= 10000m)

open System.Diagnostics.Contracts

[<NoCompilerInlining>]
let discount (price: int) =
    Contract.Requires(price >= 0)
    Contract.Ensures(Contract.Result<int>() >= 0)
    price / 10

[<Prove>]
let nonnegative (price: int) =
    Prove.Assume(price >= 0)
    discount price >= 0

[<NoCompilerInlining>]
let exactDiscount (price: int) =
    Contract.Requires(price >= 0)
    Contract.Ensures(Contract.Result<int>() = price / 10)
    price / 10

[<NoCompilerInlining>]
let isOld (last: System.DateTimeOffset option) (at: System.DateTimeOffset) =
    match last with
    | None -> false
    | Some l -> at <= l

// Contract mutation follows records, options and maps: it only asks whether
// a caller still proves without one clause.
type Stock = { Last: int option; Seen: Map<string, int> }
type Order = { Id: string; Quantity: int }

[<Pure; NoCompilerInlining>]
let behind (stock: Stock) (order: Order) : bool =
    Contract.Ensures(stock.Last.IsSome || not (Contract.Result<bool>()))
    Contract.Ensures(stock.Last.IsNone || Contract.Result<bool>() = (order.Quantity <= stock.Last.Value))
    match stock.Last with
    | None -> false
    | Some last -> order.Quantity <= last

[<Pure; NoCompilerInlining>]
let record (order: Order) (stock: Stock) : Stock =
    Contract.Requires(not (behind stock order))
    Contract.Ensures(behind (Contract.Result<Stock>()) order)
    { stock with Last = Some order.Quantity }

// The two orders can be one object. The trial runs each way.
[<Prove>]
let sameQuantitySameAnswer (stock: Stock) (first: Order) (second: Order) =
    first.Quantity <> second.Quantity || behind stock first = behind stock second

// `late` has no contract of its own. Its spec also relies on the contract
// of `onTime`, which calls it, and that contract notices every edit.
[<NoCompilerInlining>]
let late (stock: Stock) (order: Order) : bool =
    match stock.Last with
    | None -> false
    | Some last -> order.Quantity < last

[<Pure; NoCompilerInlining>]
let onTime (stock: Stock) (order: Order) : bool =
    Contract.Ensures(stock.Last.IsSome || Contract.Result<bool>())
    Contract.Ensures(stock.Last.IsNone || Contract.Result<bool>() = (order.Quantity >= stock.Last.Value))
    not (late stock order)

[<Prove>]
let lateOrOnTime (stock: Stock) (order: Order) = late stock order <> onTime stock order

// Trials run under an opaque helper like the proofs they stand for, and say so.
[<OpaqueDeterministic; NoCompilerInlining>]
let tag (name: string) : int = name.Length * 31

[<NoCompilerInlining>]
let within (size: int) (limit: int) = size <= limit

[<Prove>]
let tagWithinItself (name: string) = within (tag name) (tag name)

[<NoCompilerInlining>]
let stamp (name: string) : int =
    Contract.Ensures(Contract.Result<int>() = tag name)
    tag name

[<Prove>]
let stampIsTag (name: string) = stamp name = tag name

// The state machine contains the call, but this task is not a spec.
let sendLater price = task {
    do! System.Threading.Tasks.Task.Yield()
    return exactDiscount price
}

[<NoCompilerInlining>]
let isSmall (n: int) = n < 10

[<NoCompilerInlining>]
let size n = if isSmall n then 1 else 2

[<Prove>]
let smallHasSizeOne n = (size n = 1) = (n < 10)

[<NoCompilerInlining>]
let isBig (n: int) = n > 10

[<Prove>]
let weakBig n = n >= 0 || not (isBig n)

[<NoCompilerInlining>]
let category n = if isBig n then 2 else 1

[<Prove>]
let bigHasSizeTwo n = (category n = 2) = (n > 10)

[<NoCompilerInlining>]
let increment (n: int) = n + 1

[<Prove>]
let incrementsByOne n = increment n = n + 1

[<NoCompilerInlining>]
let wrappedIncrement n = increment n

[<Prove; NoCompilerInlining>]
let incrementSafety n = wrappedIncrement n |> ignore

[<Prove>]
let throughSafety n =
    incrementSafety n
    true

[<NoCompilerInlining>]
let exactProxy income = exact income

[<Prove>]
let indirectAssertion income =
    Contract.Assert(exactProxy income = (income <= 10000m))

type Item = { Key: string; Version: int }

[<Deterministic; NoCompilerInlining>]
let bump (item: Item) = { item with Version = item.Version + 1 }

[<Prove>]
let bumpVersion item = (bump item).Version = item.Version + 1

[<NoCompilerInlining>]
let judge (last: int) (item: Item) =
    if item.Version < last then Error "old" else Ok item.Version

[<Prove>]
let acceptsCurrent last item =
    match judge last item with
    | Ok n -> n = item.Version && n >= last
    | Error _ -> item.Version < last

[<NoCompilerInlining>]
let chooseCase accept (value: int) = if accept then Ok value else Error value

[<Prove>]
let chosenCase accept value =
    match chooseCase accept value with
    | Ok n -> accept && n = value
    | Error n -> not accept && n = value

[<NoCompilerInlining>]
let approve x : Result<unit, string> = if x < 10 then Error "small" else Ok ()

[<Prove>]
let approvesAtTen x =
    match approve x with
    | Ok () -> x >= 10
    | Error _ -> x < 10

[<NoCompilerInlining>]
let isLarge (n: int) = n > 100

[<Prove>]
let weakLarge () = isLarge 500

[<NoCompilerInlining>]
let positiveLarge n = n > 0 && isLarge n

// This never reaches the comparison.
[<Prove>]
let zeroIsNotLarge () = not (positiveLarge 0)

// This spec is wrong before any change, so it cannot judge one.
[<Prove>]
let alwaysLarge n = positiveLarge n
