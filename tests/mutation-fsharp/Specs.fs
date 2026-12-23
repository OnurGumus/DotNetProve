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
