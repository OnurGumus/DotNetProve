module Orders

// Release copies these small helpers into their callers. A copied
// precondition is still the caller's to establish.
open System
open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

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

let inline throwing (quantity: int) =
    if quantity < 0 then raise (ArgumentException "quantity")

let inline identity (quantity: int) =
    Contract.Ensures((Contract.Result<int>() = quantity))
    quantity

let trusted (quantity: int) =
    Prove.Assume((quantity >= 0))
    quantity

[<MethodImpl(MethodImplOptions.NoInlining)>]
let isPositive (quantity: int) = quantity > 0

// This condition is the helper's own.
let requirePositive (quantity: int) = Contract.Requires(isPositive quantity)

// A clause named on some other type is not a contract.
type Validator =
    static member inline Assume(quantity: int) = quantity
    static member inline Requires(quantity: int) = quantity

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

[<ProveFails "throws">]
let copiedEndBlockThenRequires quantity =
    ended quantity |> ignore
    Contract.Requires((quantity > -5))
    quantity >= 0

[<ProveFails "breaks a Requires inlined from a helper">]
let copiedPredicate quantity =
    requirePositive quantity
    quantity > 0

// The written Ensures shares its source range with the copied one.
[<NoThrow; ProveFails "skipped: a contract block">]
let sharedEnsures (quantity: int) =
    Contract.Ensures((identity (Contract.Result<int>()) = quantity))
    1

// The source can't settle these, so the proof depends on the clause.
[<Prove>]
let unsettledAssume quantity = trusted (Validator.Assume quantity) >= 0

[<Prove>]
let unsettledRequires quantity = positive (Validator.Requires quantity) > 0

[<Prove>]
let unsettledName (requires: int) = positive requires > 0

[<Prove>]
let unsettledThrow (quantity: int) =
    throwing quantity
    Contract.Requires((quantity > -5))
    quantity >= 0

[<Prove>]
let ownRequires (quantity: int) =
    Contract.Requires((quantity > 0))
    quantity > 0

[<Prove>]
let ownGuard (quantity: int) =
    ArgumentOutOfRangeException.ThrowIfNegative quantity
    quantity >= 0

[<Prove>]
let ownThrow (quantity: int) =
    if quantity < 0 then invalidArg "quantity" "negative"
    Contract.Requires((quantity < 5))
    quantity >= 0

[<Prove>]
let unsettledWrapper (quantity: int) =
    requires (quantity > 0)
    quantity > 0

[<Prove>]
let unsettledAssuming (quantity: int) =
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

// The predicate sees the result of the method that states the Ensures.
let resultInPredicate (quantity: int) =
    Contract.Ensures(Contract.ForAll(0, 1, fun _ -> Contract.Result<int>() = quantity))
    quantity

// F# compares a union value through temporaries and uses the same slots
// again in the next statement. Each holds the result or a case, so the
// statements can still be read one at a time.
type Verdict =
    | Accepted
    | Duplicate
    | Stale

let verdict (quantity: int) : Verdict =
    Contract.Ensures((Contract.Result<Verdict>() <> Accepted || quantity > 0))
    Contract.Ensures((Contract.Result<Verdict>() = Stale || quantity > 0))
    if quantity > 0 then Accepted else Stale

// A quantity of zero is stale.
[<ProveFails("breaks its Ensures")>]
let wrongVerdict (quantity: int) : Verdict =
    Contract.Ensures((Contract.Result<Verdict>() <> Stale || quantity > 0))
    if quantity > 0 then Accepted else Stale

[<Prove>]
let usesVerdict (quantity: int) = verdict quantity <> Accepted || quantity > 0

// The body compares a case through the same slot.
let acceptedOrPositive (given: Verdict) (quantity: int) : int =
    Contract.Requires((given <> Stale))
    Contract.Requires((given = Accepted || quantity > 0))
    Contract.Ensures((Contract.Result<int>() > 0 || given = Accepted))
    if given = Accepted then 0 else quantity

let firstCheck (quantity: int) : Result<int, string> = if quantity > 0 then Ok quantity else Error "low"

// The match in the Ensures and the one in the body share a slot. Both arms
// of the `if` meet at the new store and the match branches after it.
let checkedTwice (quantity: int) (twice: bool) : Result<int, string> =
    Contract.Ensures(match Contract.Result<Result<int, string>>() with Ok value -> value <= 100 | Error _ -> true)
    let picked = if twice then firstCheck (quantity % 40 * 2) else firstCheck (quantity % 40)
    match picked with
    | Ok value -> Ok(value + 1)
    | Error _ -> Error "low"

[<ProveFails("breaks its Ensures")>]
let wrongCheckedTwice (quantity: int) (twice: bool) : Result<int, string> =
    Contract.Ensures(match Contract.Result<Result<int, string>>() with Ok value -> value <= 70 | Error _ -> true)
    let picked = if twice then firstCheck (quantity % 40 * 2) else firstCheck (quantity % 40)
    match picked with
    | Ok value -> Ok(value + 1)
    | Error _ -> Error "low"

type Counter = { mutable Count: int }

// This local reads memory, and an Ensures runs after the body.
[<ProveFails("skipped: a contract block that sets local 0 beside an Ensures")>]
let countedVerdict (counter: Counter) : Verdict =
    let before = counter.Count
    Contract.Ensures((Contract.Result<Verdict>() = Accepted || counter.Count = before + 1))
    counter.Count <- counter.Count + 1
    Duplicate

[<Pure; System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let small (quantity: int) : bool =
    Contract.Ensures(Contract.Result<bool>() = (quantity < 100))
    quantity < 100

// Across `&&` the compiler keeps the comparison with the result in a
// temporary. A value computed from the result exists after the body only.
let smallVerdict (quantity: int) : Verdict =
    Contract.Ensures((Contract.Result<Verdict>() = Accepted) = (quantity > 0 && small quantity))
    if quantity > 0 && small quantity then Accepted else Stale

[<ProveFails("breaks its Ensures")>]
let wrongSmallVerdict (quantity: int) : Verdict =
    Contract.Ensures((Contract.Result<Verdict>() = Accepted) = (quantity > 0 && small quantity))
    if quantity > 0 then Accepted else Stale

// A call on the result, kept in a temporary before the comparison.
let staleQuantity (quantity: int) : int =
    Contract.Ensures(verdict (Contract.Result<int>()) = Stale)
    if quantity > 0 then 0 else quantity

// A fixed argument does not make the value read from memory fixed.
[<Pure; System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let readCount (counter: Counter) (given: Verdict) =
    if given = Accepted then counter.Count else 0

[<ProveFails("skipped: a contract block that sets local")>]
let capturedCount (counter: Counter) =
    let before = readCount counter Accepted
    Contract.Ensures(counter.Count = before)
    counter.Count <- counter.Count + 1

// One path through the body still reads the case stored before the Ensures.
[<ProveFails("skipped: a contract block that sets local 0 for code outside its statement")>]
let keptOnOnePath (quantity: int) : Verdict =
    let mutable answer = Accepted
    Contract.Ensures((Contract.Result<Verdict>() <> answer || quantity <= 5))
    if quantity > 5 then answer <- Stale
    if quantity > 9 then Duplicate else answer

// The entry pass reads the OldValue operand without running the store
// just before the Ensures. It must never capture a default null here.
[<ProveFails("skipped: a contract block")>]
let oldSingleton (quantity: int) =
    let c = Accepted
    Contract.Ensures(not (obj.ReferenceEquals(Contract.OldValue(c), c)))
    quantity

[<MethodImpl(MethodImplOptions.NoInlining)>]
let percent (part: int) (total: int) =
    Contract.Requires(total > 0 && part >= 0 && part <= total)
    int (int64 part * 100L / int64 total)

let plain (n: int) = percent 1 n
let safePlain (n: int) = if n > 0 then percent 1 n else 0
let copiedPlain n = positive n
let unrelated n = n + 1

[<MethodImpl(MethodImplOptions.NoInlining)>]
let letter (text: string) (index: int) =
    Contract.Requires(not (isNull text) && index >= 0 && index < text.Length)
    text.[index]

let outside (text: string) = if isNull text then ' ' else letter text text.Length

[<Prove>]
let markedTask () = task {
    do! System.Threading.Tasks.Task.Yield()
    return percent 1 2 |> ignore
}

let safeTask () = task {
    do! System.Threading.Tasks.Task.Yield()
    percent 1 2 |> ignore
    return false
}

let plainTask (n: int) = task {
    do! System.Threading.Tasks.Task.Yield()
    return percent 1 n
}

let asyncPlain (n: int) = task {
    do! System.Threading.Tasks.Task.Yield()
    if n > 0 then return percent 1 n
    else return 0
}

// A closure's checked call belongs to the method that creates it.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let applyTo (value: int) (f: int -> int) = f value

let safeClosure (n: int) = if n > 0 then applyTo 1 (fun part -> percent part n) else 0
let plainClosure (n: int) = applyTo 1 (fun part -> percent part n)

// Nothing here runs the closure, so its guard cannot be checked.
let returnedClosure (n: int) = Some (fun part -> percent part n)

// The ownership pass must inspect both the contract arguments and the body.
// The scalar proof must still run for callers selected by --check-callers.
[<NoThrow; Pure; MethodImpl(MethodImplOptions.NoInlining)>]
let private positiveCount n =
    Contract.Requires(n > 0)
    Contract.Ensures(Contract.Result<int>() = n)
    n

[<CheckOwnership; MethodImpl(MethodImplOptions.NoInlining)>]
let missingGuard n = positiveCount n

[<CheckOwnership; MethodImpl(MethodImplOptions.NoInlining)>]
let guardedCount n = if n > 0 then positiveCount n else 0

[<Pure; NoThrow; MethodImpl(MethodImplOptions.NoInlining)>]
let readLimit ([<Borrowed>] stock: int[]) =
    Contract.Requires(not (isNull stock) && stock.Length > 0)
    Contract.Ensures(Contract.Result<int>() = Math.Max(0, Contract.OldValue(stock.[0])))
    if stock.[0] > 0 then positiveCount stock.[0] else 0

[<MethodImpl(MethodImplOptions.NoInlining)>]
let private writeAndTest (stock: int[]) =
    stock.[0] <- 0
    true

[<MethodImpl(MethodImplOptions.NoInlining)>]
let badClause ([<Borrowed>] stock: int[]) =
    Contract.Requires(not (isNull stock) && stock.Length > 0)
    Contract.Requires(writeAndTest stock)
    stock.[0]

[<ProveFails("breaks its Ensures"); NoThrow; MethodImpl(MethodImplOptions.NoInlining)>]
let wrongLimit ([<Borrowed>] stock: int[]) =
    Contract.Requires(not (isNull stock) && stock.Length > 0)
    Contract.Requires(stock.Length = 1 && stock.[0] = 0)
    Contract.Ensures(Contract.Result<int>() = stock.[0])
    stock.[0] + 1

let guardedCleanup n =
    try if n > 0 then positiveCount n else 0
    finally if n > 0 then positiveCount n |> ignore

let uncheckedCleanup n =
    try 1
    finally positiveCount n |> ignore

let caughtPrecondition n =
    try positiveCount n
    with _ -> 0

[<NoThrow; MethodImpl(MethodImplOptions.NoInlining)>]
let throughCleanup n =
    Contract.Requires(n > 0)
    Contract.Ensures(Contract.Result<int>() = n)
    try positiveCount n
    finally positiveCount n |> ignore

let chain n = if n > 0 then throughCleanup n else 0
