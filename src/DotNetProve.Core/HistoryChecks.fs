module DotNetProve.Core.HistoryChecks

open System
open System.Diagnostics.Contracts
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// A byte count of -1 denotes a scalar or union. Record sizes must fit in bits.
[<Pure; NoCompilerInlining>]
let StateWidth bytes union scalar =
    Contract.Ensures(Contract.Result<int>() =
        (if bytes < -1 || bytes > Int32.MaxValue / 8 then -1
         elif bytes = -1 then (if union then 32 else scalar)
         else bytes * 8))
    if bytes < -1 || bytes > Int32.MaxValue / 8 then -1
    else MachineRules.DomainBits bytes union scalar

[<Pure; NoCompilerInlining>]
let RecordWidth bytes =
    Contract.Ensures((Contract.Result<int>() = -1) = (bytes <= 0 || bytes > Int32.MaxValue / 8))
    Contract.Ensures(Contract.Result<int>() = -1 ||
        Contract.Result<int>() > 0 && int64 (Contract.Result<int>()) = int64 bytes * 8L)
    if bytes > 0 then StateWidth bytes false 0 else -1

// The last bit must be inside the record, even for the final field.
[<Pure; NoCompilerInlining>]
let FieldEnd offset bits bytes =
    Contract.Ensures((Contract.Result<int>() = -1) =
        (bits <= 0 || bits > 64 || offset < 0 || bytes <= 0 || bytes > Int32.MaxValue / 8 ||
         int64 offset * 8L + int64 bits > int64 bytes * 8L))
    Contract.Ensures(Contract.Result<int>() = -1 ||
        Contract.Result<int>() >= 0 && int64 (Contract.Result<int>()) + 1L = int64 offset * 8L + int64 bits)
    if offset < 0 || bits < 1 || bits > 64 || 8L * int64 offset + int64 bits > int64 (RecordWidth bytes) then -1
    else MachineRules.FieldHigh offset bits

[<Pure>]
let FieldLow high bits =
    Contract.Requires(bits >= 1 && bits <= 64)
    Contract.Requires(high >= bits - 1 && high < Int32.MaxValue)
    Contract.Ensures(Contract.Result<int>() >= 0 && int64 (Contract.Result<int>()) + int64 bits = int64 high + 1L)
    high + 1 - bits

// Project sign-extended enum literals to their stored width.
[<Pure>]
let Member (value: uint64) bits =
    Contract.Requires(bits > 0 && bits <= 64)
    Contract.Ensures(Contract.Result<uint64>() = (value &&& QueryRules.wordMask bits))
    Contract.Ensures(Contract.Result<uint64>() <= QueryRules.wordMask bits)
    (value <<< (64 - bits)) >>> (64 - bits)

[<Pure>]
let FieldAllowed actual expected offset bytes =
    Contract.Ensures(Contract.Result<bool>() =
        (actual = expected && actual >= 1 && actual <= 64 && offset >= 0 &&
         bytes <= Int32.MaxValue / 8 && 8L * int64 offset + int64 actual <= 8L * int64 bytes))
    actual = expected && FieldEnd offset actual bytes >= 0

[<Pure>]
let Predicate state count observed flag matches =
    Contract.Ensures(Contract.Result<bool>() =
        (state && (if observed then count = 2 && flag else count = 1 || count = 3 && matches)))
    state && MachineRules.Predicate count observed flag matches

[<Pure>]
let CompatibleContracts transition explicitSpec predicate =
    Contract.Ensures(not (Contract.Result<bool>()) = (transition || explicitSpec && predicate))
    not transition && (not explicitSpec || not predicate)

[<Pure>]
let ValidInitial failed (answer: string) excluding =
    Contract.Ensures(Contract.Result<bool>() =
        (not failed && (if excluding then answer = "unsat" else answer = "sat")))
    not failed && not (isNull answer) && MachineRules.InitialAnswer answer excluding

// After checking initialization, rebase the first predicate obligation.
[<Pure>]
let TransitionChecks steps initial =
    Contract.Requires(initial >= 0 && steps >= initial)
    Contract.Ensures(Contract.Result<int>() >= 0 && int64 (Contract.Result<int>()) + int64 initial = int64 steps)
    Contract.Ensures(Contract.Result<int>() = 0 ||
        MachineRules.WitnessKind (steps - 1) initial steps false = WitnessPart.Transition)
    steps - initial

// Only an unsatisfiable query closes the node.
[<Pure>]
let Successor (answer: string) =
    Contract.Ensures((Contract.Result<int>() = 1) = (answer = "sat"))
    Contract.Ensures((Contract.Result<int>() = 0) = (answer = "unsat"))
    Contract.Ensures((Contract.Result<int>() = -1) = (answer <> "sat" && answer <> "unsat"))
    if isNull answer then -1
    else
        match SolverProtocol.Coverage answer with
        | Reachability.Possible -> 1
        | Reachability.Impossible -> 0
        | _ -> -1

[<Pure>]
let SourceCover identities graph =
    Contract.Ensures(Contract.Result<bool>() = (identities && graph))
    Contract.Ensures(not (Contract.Result<bool>() && MachineRules.FinalCover identities graph))
    identities && not (MachineRules.FinalCover identities graph)

[<Pure>]
let CanRefine (round: int) limit =
    Contract.Ensures(Contract.Result<bool>() = (round >= 0 && round < limit))
    round >= 0 && round < limit

[<Pure>]
let RefinementProgress initial state =
    Contract.Ensures(not (Contract.Result<bool>()) = (not initial && not state))
    initial || state

[<Pure>]
let IncludeCommand kind =
    Contract.Ensures(Contract.Result<bool>() = (kind = WitnessPart.Transition || kind = WitnessPart.Edge))
    match kind with
    | WitnessPart.Transition | WitnessPart.Edge -> true
    | _ -> false
