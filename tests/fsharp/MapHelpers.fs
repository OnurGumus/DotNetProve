module MapHelpers
open System.Diagnostics.Contracts

[<NoThrow; NoOverflow>]
let applyFee (amount: int) =
    Contract.Requires(0 <= amount && amount <= 1000000)
    Contract.Ensures(Contract.Result<int>() = amount + 5)
    amount + 5

let bill (amounts: int[]) =
    let result = Array.zeroCreate<int> amounts.Length
    let mutable i = 0
    while i < amounts.Length do
        result[i] <- applyFee amounts[i]
        i <- i + 1
    result

[<Prove; NoThrow; NoOverflow>]
let eachBill (amounts: int[]) =
    Prove.Assume(amounts.Length <= 100000)
    Prove.Assume(Contract.ForAll(0, amounts.Length, fun i -> 0 <= amounts[i] && amounts[i] <= 1000000))
    Prove.Modifies(amounts, 0, 0)
    let result = bill amounts
    result.Length = amounts.Length &&
        Contract.ForAll(0, amounts.Length, fun i -> result[i] = amounts[i] + 5)

[<ProveFails("breaks the Requires of MapHelpers::applyFee"); NoThrow>]
let invalidAmount (amounts: int[]) =
    Prove.Assume(amounts.Length = 1 && amounts[0] = -1)
    (bill amounts).Length = 1

[<Prove; NoThrow; NoOverflow>]
let capturedBill (amounts: int[]) =
    Prove.Assume(amounts.Length <= 100000)
    Prove.Assume(Contract.ForAll(0, amounts.Length, fun i -> 0 <= amounts[i] && amounts[i] <= 1000000))
    Prove.Modifies(amounts, 0, 0)
    let result = Array.zeroCreate<int> amounts.Length
    let mutable i = 0
    while i < amounts.Length do
        result[i] <- applyFee amounts[i]
        i <- i + 1
    result.Length = amounts.Length &&
        Contract.ForAll(0, amounts.Length, fun i -> result[i] = amounts[i] + 5)
