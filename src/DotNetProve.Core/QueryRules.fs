module DotNetProve.Core.QueryRules

open System.Diagnostics.Contracts
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

[<Pure; NoCompilerInlining>]
let Timeout parsed seconds =
    Contract.Ensures(Contract.Result<int>() >= 0)
    Contract.Ensures(if parsed && seconds >= 0 then Contract.Result<int>() = seconds
                     else Contract.Result<int>() = 300)
    match parsed, seconds with
    | true, value when value >= 0 -> value
    | _ -> 300

// Zero means unlimited time. A finite retry must have time left.
[<Pure; NoCompilerInlining>]
let Remaining budget spent =
    Contract.Requires(spent >= 0 && spent < budget)
    Contract.Ensures(Contract.Result<int>() > 0 && int64 (Contract.Result<int>()) + int64 spent = int64 budget)
    budget - spent

[<Pure>]
let TrialBudget budget quantified loads =
    Contract.Requires(budget >= 0)
    Contract.Ensures(Contract.Result<int>() =
        (if quantified || loads <= 0 || (budget > 0 && budget <= 250) then 0 else 150))
    Contract.Ensures(budget = 0 || Contract.Result<int>() < budget)
    if SolverProtocol.TryDecimalWitness quantified loads budget then SolverProtocol.TrialMilliseconds else 0

// A failed sample says nothing about the full input domain.
[<Pure>]
let TrialWitness (answer: string) =
    Contract.Requires(not (isNull answer))
    Contract.Ensures(Contract.Result<bool>() = (answer = "sat"))
    SolverProtocol.Coverage answer = Reachability.Possible

// A width of 64 needs its own case because CLR shifts mask the count.
[<Pure; NoCompilerInlining>]
let internal wordMask bits =
    Contract.Requires(bits >= 1 && bits <= 64)
    Contract.Ensures(Contract.Result<uint64>() =
        (if bits = 64 then System.UInt64.MaxValue else (1UL <<< bits) - 1UL))
    System.UInt64.MaxValue >>> (64 - bits)

// Move the sign bit to the top before the arithmetic shift. Negate as
// an unsigned word so the magnitude of Int64.MinValue fits.
[<Pure>]
let Magnitude (word: uint64) bits =
    Contract.Requires(bits >= 1 && bits <= 64)
    Contract.Ensures(Contract.Result<uint64>() <= (1UL + (wordMask bits >>> 1)))
    Contract.Ensures(Contract.Result<uint64>() =
        ((if word &&& (1UL + (wordMask bits >>> 1)) = 0UL then word else ~~~word + 1UL)
         &&& wordMask bits))
    let shift = 64 - bits
    let signed = int64 (word <<< shift) >>> shift
    if signed >= 0L then uint64 signed else 0UL - uint64 signed

[<Pure>]
let NegativeBound bound bits =
    Contract.Requires(bound >= 0)
    Contract.Requires(bits >= 1 && bits <= 64)
    Contract.Ensures(((Contract.Result<uint64>() + uint64 bound) &&& wordMask bits) = 0UL)
    Contract.Ensures(Contract.Result<uint64>() <= wordMask bits)
    (0UL - uint64 bound) &&& wordMask bits

[<Pure>]
let CanRefine (answer: string) smaller =
    Contract.Ensures(not (Contract.Result<bool>()) = (answer <> "sat" || not smaller))
    smaller && answer = "sat"
