module Orders

open System
open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

module External =
    // F# copies a small function into its callers, which hides the call.
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let score (customer: string) (region: int) = int (sin (float (customer.Length * region)) * 100.0)
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let pick (count: int) = Random.Shared.Next count

[<AssumeContract("Orders/External::score")>]
let scoreContract (customer: string) (region: int) : int =
    Contract.Requires((not (isNull customer) && customer.Length > 0))
    Contract.Ensures((Contract.Result<int>() >= 0))
    Contract.Ensures((Contract.Result<int>() <= 100))
    Unchecked.defaultof<int>

[<AssumeContract("Orders/External::pick")>]
let pickContract (count: int) : int =
    Contract.Requires((count > 0))
    Contract.Ensures((Contract.Result<int>() < count))
    0

[<Prove>]
let inRange (customer: string) region =
    Contract.Requires((not (isNull customer) && customer.Length > 0))
    let score = External.score customer region
    score >= 0 && score <= 100

[<ProveFails "breaks the Requires of Orders::scoreContract">]
let emptyCustomer (customer: string) region = External.score customer region >= 0

[<Prove>]
let below count = count <= 0 || External.pick count < count

[<ProveFails "returns false">]
let notNegative count = count <= 0 || External.pick count >= 0
