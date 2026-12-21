module Orders

// Release copies these small helpers into their callers. A copied
// precondition is still the caller's to establish.
open System
open System.Diagnostics.Contracts

let positive (quantity: int) =
    Contract.Requires((quantity > 0))
    quantity

let guarded (quantity: int) =
    ArgumentOutOfRangeException.ThrowIfNegative quantity
    quantity

let inline ended (quantity: int) =
    if quantity < 0 then raise (ArgumentException "quantity")
    Contract.EndContractBlock()
    quantity

let same (quantity: int) =
    Contract.Ensures((Contract.Result<int>() = quantity))
    quantity

// These only pass on a condition that the caller writes.
let inline requires condition = Contract.Requires((condition: bool))
[<CompiledName "Assuming">]
let inline assuming condition = Prove.Assume condition

[<ProveFails "breaks a Requires inlined from a helper">]
let copiedRequires quantity = positive quantity > 0

[<ProveFails "breaks a Requires inlined from a helper">]
let copiedIntoLet quantity =
    let kept = positive quantity
    kept > 0

[<ProveFails "breaks a Requires inlined from a helper">]
let copiedAfterWork (quantity: int) =
    let half = quantity / 2
    positive half > 0

[<ProveFails "breaks a Requires inlined from a helper">]
let copiedOnBranch (quantity: int) = if quantity > -3 then positive quantity > 0 else true

[<ProveFails "breaks a Requires inlined from a helper">]
let copiedAfterOwn (quantity: int) =
    Contract.Requires((quantity > -5))
    positive quantity > -5

[<ProveFails "ThrowIfNegative">]
let copiedGuard quantity = guarded quantity >= 0

[<ProveFails "throws">]
let copiedEndBlock quantity = ended quantity >= 0

[<NoThrow; ProveFails "breaks a Requires inlined from a helper">]
let copiedIntoNoThrow (quantity: int) = positive quantity + 0

[<ProveFails "breaks a Requires inlined from a helper">]
let copiedIntoContract (quantity: int) =
    Contract.Ensures((Contract.Result<int>() > 0))
    positive quantity

[<Prove>]
let ownRequires (quantity: int) =
    Contract.Requires((quantity > 0))
    quantity > 0

[<Prove>]
let ownGuard (quantity: int) =
    ArgumentOutOfRangeException.ThrowIfNegative quantity
    quantity >= 0

[<Prove>]
let ownThroughWrapper (quantity: int) =
    requires (quantity > 0)
    quantity > 0

[<Prove>]
let assumedThroughWrapper (quantity: int) =
    assuming (quantity > 0)
    quantity > 0

[<Prove>]
let establishedByOwn (quantity: int) =
    Contract.Requires((quantity > 5))
    positive quantity > 5

[<Prove>]
let establishedOnBranch (quantity: int) = if quantity > 3 then positive quantity > 3 else true

// The copied Ensures describes the helper's result, not this Boolean.
[<Prove>]
let copiedEnsures quantity = same quantity = quantity

let next (quantity: int) =
    Contract.Requires((quantity < Int32.MaxValue))
    Contract.Ensures((Contract.Result<int>() = quantity + 1))
    same quantity + 1

[<Prove>]
let usesNext (quantity: int) = quantity = Int32.MaxValue || next quantity > quantity
