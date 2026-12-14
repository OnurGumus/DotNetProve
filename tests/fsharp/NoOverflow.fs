module OverflowChecks

open System.Diagnostics.Contracts

[<NoOverflow>]
let safeNext (n: int) =
    Contract.Requires(n < System.Int32.MaxValue)
    n + 1

[<NoOverflow; ProveFails("overflows (unchecked add, Int32)")>]
let next (n: int) = n + 1

[<NoOverflow; ProveFails("overflows (unchecked sub, UInt32)")>]
let previous (n: uint32) = n - 1u

[<NoOverflow; NoAlloc>]
let total (price: int) (quantity: int) =
    Prove.Assume(price >= 0 && price <= 1000)
    Prove.Assume(quantity >= 0 && quantity <= 1000)
    price * quantity
