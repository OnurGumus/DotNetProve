// F# records, unions-free business rules and contracts, the F# twin of
// tests/csharp/Pricing.cs.
module Specs

open System.Diagnostics.Contracts

type Tier =
    | Basic = 0
    | Silver = 1
    | Gold = 2

type Order = { Total: int; Tier: Tier }

let discount (o: Order) =
    Contract.Requires(o.Total >= 0)
    Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= o.Total)
    match o.Tier with
    | Tier.Gold -> o.Total / 5
    | Tier.Silver -> o.Total / 10
    | _ -> 0

[<Prove>]
let discountNeverExceedsTotal (total: int) (t: Tier) =
    Prove.Assume(total >= 0)
    discount { Total = total; Tier = t } <= total

[<ProveFails("breaks the Requires of")>]
let negativeTotal (total: int) = discount { Total = total; Tier = Tier.Gold } >= 0

[<Prove>]
let clampInRange (x: int) = let c = System.Math.Clamp(x, 3, 5) in c >= 3 && c <= 5

// Unions: each case is a class of a closed hierarchy, so a match is proved
// case by case.
type Shape =
    | Square of side: int
    | Rect of w: int * h: int

let area s =
    match s with
    | Square a -> a * a
    | Rect (w, h) -> w * h

[<Prove>]
let squareAreaNonNegative (s: Shape) =
    match s with
    | Square a ->
        Prove.Assume(a >= 0 && a <= 46340)
        area s >= 0
    | Rect _ -> true

// Rectangles overflow: 46341 * 46341 doesn't fit an int.
[<ProveFails("returns false")>]
let anyAreaNonNegative (s: Shape) =
    match s with
    | Square a -> Prove.Assume(a >= 0 && a <= 46340)
    | Rect (w, h) -> Prove.Assume(w >= 0 && h >= 0)
    area s >= 0

type Customer = { Id: int }

// A constructor's object is new: its F# field is null until the
// constructor stores it, not "never null". Its division by zero is found.
type Ledger =
    val Buyer: Customer
    val Total: int
    [<ProveFails("divides by zero")>]
    new(c: Customer, d: int) = { Buyer = c; Total = 100 / d }

// Names z3 can't take as they are (a prime, spaces): encoded in SMT, shown
// as written (z3 failed with "unexpected character" before).
[<Prove>]
let primedNames (x': int) (``two words``: int) =
    Prove.Assume(x' > 0 && x' < 100)
    x' + ``two words`` <> ``two words``

[<ProveFails("x' = 5")>]
let primedFails (x': int) = x' <> 5
