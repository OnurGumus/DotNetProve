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
