// Recursion is induction: a recursive call takes the function's own
// Ensures, so it needs a measure that goes down (Prove.Decreases).
module Recursion
open System.Diagnostics.Contracts

let rec sum (n: int) : int =
    Prove.Decreases(int64 n)
    Contract.Requires(n >= 0 && n <= 1000)
    Contract.Ensures((Contract.Result<int>() = n * (n + 1) / 2))
    if n = 0 then 0 else n + sum (n - 1)

[<ProveFails("doesn't go down")>]
let rec forever (n: int) : int =
    Prove.Decreases(int64 n)
    Contract.Requires(n >= 0)
    Contract.Ensures((Contract.Result<int>() = 42))
    1 * forever n

[<Prove>]
let usesSum (k: int) =
    Prove.Assume(k >= 0 && k <= 1000)
    sum k = k * (k + 1) / 2

// Each call has to decrease the same counter, including the second
// call, which sees the first one's remaining balance.
let rec drain (a: int[]) (branch: bool) : int =
    Contract.Requires(not (isNull a) && a.Length = 1 && a.[0] >= 0)
    Prove.Modifies(a, 0, 1)
    Contract.Ensures(a.[0] >= 0 && Contract.Result<int>() >= 0)
    Contract.Ensures(int64 a.[0] + int64 (Contract.Result<int>()) = int64 (Contract.OldValue(a.[0])))
    if a.[0] = 0 then 0
    else
        a.[0] <- a.[0] - 1
        let first = if branch then drain a false else 0
        1 + first + drain a branch

[<Prove>]
let usesDrain (n: int) (branch: bool) =
    Prove.Assume(n >= 0)
    let a = [| n |]
    let count = drain a branch
    count >= 0 && a.[0] >= 0 && int64 count + int64 a.[0] = int64 n

[<ProveFails("Contract.OldValue measure")>]
let rec stalled (a: int[]) : int =
    Contract.Requires(not (isNull a) && a.Length = 1 && a.[0] = 1)
    Prove.Modifies(a, 0, 1)
    Contract.Ensures(Contract.Result<int>() = Contract.OldValue(a.[0]))
    stalled a

[<ProveFails("breaks its Ensures")>]
let rec miscount (a: int[]) : int =
    Contract.Requires(not (isNull a) && a.Length = 1 && a.[0] >= 0 && a.[0] <= 1)
    Prove.Modifies(a, 0, 1)
    Contract.Ensures(Contract.Result<int>() = Contract.OldValue(a.[0]))
    if a.[0] = 0 then 0
    else
        a.[0] <- a.[0] - 1
        miscount a

// Tail recursion still has to decrease the string length.
[<NoThrow; NoOverflow>]
let rec lastUnit (text: string) : char =
    Contract.Requires(text.Length > 0)
    Contract.Ensures(Contract.Result<char>() = text[text.Length - 1])
    if text.Length = 1 then text[0] else lastUnit (text.Remove(0, 1))

[<ProveFails("string length that doesn't go down")>]
let rec stalledText (text: string) : int =
    Contract.Ensures(Contract.Result<int>() = 42)
    stalledText (text.Substring(0))
