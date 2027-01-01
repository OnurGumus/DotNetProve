module DotNetProve.Core.ScheduleSteps

open System.Diagnostics.Contracts
open type System.Reflection.Metadata.ILOpCode
open DotNetProve.Core.IlRules
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// Only independent shared actions can be omitted from the next schedule prefix.
[<Pure; NoCompilerInlining>]
let Commute (regionA: int) regionB writeA writeB (a: uint64) sizeA (b: uint64) sizeB =
    Contract.Requires(sizeA = 1 || sizeA = 4)
    Contract.Requires(sizeB = 1 || sizeB = 4)
    Contract.Ensures(not (Contract.Result<bool>()) =
        (regionA = regionB && (writeA || writeB) && (a - b < uint64 sizeB || b - a < uint64 sizeA)))
    ScheduleReduction.Independent (regionA = regionB) (writeA || writeB) a sizeA b sizeB

[<Pure; NoCompilerInlining>]
let NextSleep sleeping worker independent =
    Contract.Requires(sleeping >= 0 && sleeping <= 15)
    Contract.Requires(worker >= 0 && worker < 4)
    Contract.Ensures(Contract.Result<int>() = (if independent then sleeping ||| (1 <<< worker) else sleeping))
    Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= 15)
    if independent then WorkerRules.IncludeWorker sleeping worker else sleeping

[<Pure; NoCompilerInlining>]
let Pruned runnable sleeping =
    Contract.Ensures(not (Contract.Result<bool>()) = ((runnable &&& ~~~sleeping) <> 0))
    ScheduleReduction.Eligible runnable sleeping = 0

[<Pure>]
let FirstLocal chosen worker =
    Contract.Requires(chosen >= -1 && chosen < 4)
    Contract.Requires(worker >= 0 && worker < 4)
    Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() < 4)
    Contract.Ensures(if chosen = -1 then Contract.Result<int>() = worker else Contract.Result<int>() = chosen)
    if chosen < 0 then worker else chosen

// Stop on a runnable worker or the first repeated waiter.
[<Pure; NoCompilerInlining>]
let FollowWait gate seen worker =
    Contract.Requires(seen >= 0 && seen <= 15)
    Contract.Requires(worker >= 0 && worker < 4)
    Contract.Ensures(not (Contract.Result<bool>()) = (gate < 0 || (seen &&& (1 <<< worker)) <> 0))
    gate >= 0 && not (WorkerRules.ContainsWorker seen worker)

[<Pure; NoCompilerInlining>]
let WaitsForOwner owner worker =
    Contract.Requires(owner >= 0 && owner < 4)
    Contract.Requires(worker >= 0 && worker < 4)
    Contract.Ensures(Contract.Result<bool>() = (owner <> worker))
    not (ScheduleReduction.CanAcquire owner worker)

// Only the final release removes the owner from the monitor map.
[<Pure; NoCompilerInlining>]
let MonitorDepth owner worker depth enter =
    Contract.Requires(owner >= -1 && owner < 4)
    Contract.Requires(worker >= 0 && worker < 4)
    Contract.Requires(depth >= 0 && (owner = -1) = (depth = 0))
    Contract.Requires(not enter || depth < System.Int32.MaxValue)
    Contract.Ensures(int64 (Contract.Result<int>()) =
        (if worker = owner then (if enter then int64 depth + 1L else int64 depth - 1L)
         elif enter && owner = -1 then 1L else -1L))
    Contract.Ensures((Contract.Result<int>() = 0) = (not enter && worker = owner && depth = 1))
    if enter then WorkerRules.AcquireDepth owner worker depth
    else ScheduleReduction.ReleaseDepth owner worker depth

[<Pure; NoCompilerInlining>]
let AtomicArity (operation: string) =
    Contract.Ensures(Contract.Result<int>() =
        (if operation = "CompareExchange" then 3
         elif operation = "Increment" || operation = "Decrement" || operation = "Read" then 1
         elif operation = "And" || operation = "Or" || operation = "Add" || operation = "Exchange" then 2
         else 0))
    match operation with
    | "Increment" | "Decrement" | "Read" -> 1
    | "Add" | "And" | "Or" | "Exchange" -> 2
    | "CompareExchange" -> 3
    | _ -> 0

[<Pure; NoCompilerInlining>]
let AtomicIndex operation stack count =
    Contract.Requires(stack >= 0)
    Contract.Ensures((Contract.Result<int>() = -1) = (count <= 0 || count > stack || count <> AtomicArity operation))
    Contract.Ensures(Contract.Result<int>() = -1 || Contract.Result<int>() >= 0 &&
        int64 (Contract.Result<int>()) + int64 count = int64 stack && Contract.Result<int>() < stack)
    Contract.Ensures(operation <> "CompareExchange" || Contract.Result<int>() = -1 ||
        int64 (Contract.Result<int>()) + 2L < int64 stack)
    if count = AtomicArity operation then WorkerRules.ArgumentStart stack count else -1

[<Pure>]
let CrossesEntry (source: int) target entry =
    Contract.Ensures(not (Contract.Result<bool>()) = (source >= entry || target < entry))
    source < entry && entry <= target

[<Pure>]
let ForkSetup started branch op =
    Contract.Ensures(not (Contract.Result<bool>()) = (started || not branch && op <> 0x45))
    match op with
    | Opcode Switch -> not started
    | _ -> not started && branch

[<Pure>]
let CopyResults (result: string) task =
    Contract.Ensures(not (Contract.Result<bool>()) = (result = "Void" || result = task))
    result <> "Void" && result <> task

[<Pure>]
let LocalInstruction op branch machine =
    Contract.Ensures(Contract.Result<bool>() = (branch || WorkerInstruction op || machine && op = 0x45))
    match op with
    | Opcode Switch when machine -> true
    | _ -> branch || WorkerInstruction op

[<Pure>]
let AwaiterAddress op (local: int) saved =
    Contract.Ensures(Contract.Result<bool>() = (local = saved && (op = 0x12 || op = 0xfe0d)))
    match op with
    | Opcode Ldloca | Opcode Ldloca_s -> local = saved
    | _ -> false

[<Pure>]
let SpillTarget spilled argument op =
    Contract.Ensures(Contract.Result<bool>() = (spilled && (argument = 0 || op = 0x12 || op = 0xfe0d)))
    match op with
    | Opcode Ldloca | Opcode Ldloca_s -> spilled
    | _ -> spilled && argument = 0

// Neither suspension nor completion may be repeated before resumption.
[<Pure>]
let BuilderReady builder pending completed =
    Contract.Ensures(not (Contract.Result<bool>()) = (not builder || pending || completed))
    builder && not pending && not completed
