module DotNetProve.Core.WorkerDispatch

open System.Diagnostics.Contracts
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

[<Pure>]
let Synchronization instance methods types (assembly: string) =
    Contract.Ensures(Contract.Result<bool>() =
        (not instance && methods = 0 && types = 0 &&
         (assembly = "System.Runtime" || assembly = "System.Private.CoreLib" || assembly = "mscorlib" ||
          assembly = "netstandard" || assembly = "System.Threading")))
    WorkerRules.SynchronizationSignature instance methods types && not (isNull assembly) &&
        PrimitiveRules.FrameworkAssembly assembly true

[<Pure>]
let WorkerResult (result: string) asynchronous isUnit =
    Contract.Ensures(not (Contract.Result<bool>()) =
        (result <> "Boolean" && result <> "Int32" && (result <> "Int64" && result <> "IntPtr" || asynchronous) &&
         (not asynchronous || not isUnit)))
    match result with
    | "Boolean" | "Int32" -> true
    | "Int64" | "IntPtr" when not asynchronous -> true
    | _ -> asynchronous && isUnit

[<Pure>]
let AtomicField operation stack count =
    Contract.Ensures((Contract.Result<int>() = -1) =
        (count < 1 || count > stack || count <> ScheduleSteps.AtomicArity operation))
    Contract.Ensures(Contract.Result<int>() = -1 || Contract.Result<int>() >= 0 &&
        int64 (Contract.Result<int>()) + int64 count = int64 stack && Contract.Result<int>() < stack)
    Contract.Ensures(operation <> "CompareExchange" || Contract.Result<int>() < 0 ||
        int64 (Contract.Result<int>()) + 2L < int64 stack)
    if stack < 0 then -1 else ScheduleSteps.AtomicIndex operation stack count

[<Pure>]
let Updated (signature: string) =
    Contract.Ensures(Contract.Result<bool>() =
        (signature = "Add(Int32&,Int32)Int32" || signature = "Increment(Int32&)Int32" ||
         signature = "Decrement(Int32&)Int32" || signature = "Add(Int64&,Int64)Int64" ||
         signature = "Increment(Int64&)Int64" || signature = "Decrement(Int64&)Int64"))
    not (isNull signature) && WorkerRules.ReturnsUpdated (WorkerRules.AtomicOperation signature)

// An unrecognized width must leave both schedules active.
[<Pure>]
let Independent regionA regionB writeA writeB (a: uint64) sizeA (b: uint64) sizeB =
    Contract.Ensures(not (Contract.Result<bool>()) =
        (sizeA <> 1 && sizeA <> 4 || sizeB <> 1 && sizeB <> 4 ||
         regionA = regionB && (writeA || writeB) && (a - b < uint64 sizeB || b - a < uint64 sizeA)))
    match sizeA, sizeB with
    | (1 | 4), (1 | 4) -> ScheduleSteps.Commute regionA regionB writeA writeB a sizeA b sizeB
    | _ -> false

[<Pure>]
let ExitRegion cleanup (source: int) (target: int) offset length =
    Contract.Ensures(Contract.Result<bool>() =
        (cleanup && offset >= 0 && source >= offset && int64 source < int64 offset + int64 length &&
         (target < offset || int64 target >= int64 offset + int64 length)))
    offset >= 0 && length > 0 && WorkerRules.RunFinally cleanup source target offset length

[<Pure>]
let Candidates runnable sleeping worker reduce =
    Contract.Requires(runnable >= 0 && runnable <= 15)
    Contract.Requires(sleeping >= 0 && sleeping <= 15)
    Contract.Requires(worker >= 0 && worker < 4)
    Contract.Ensures((Contract.Result<int>() < 0) = ((runnable &&& ~~~sleeping &&& (1 <<< worker)) = 0))
    Contract.Ensures(Contract.Result<int>() < 0 ||
        (Contract.Result<int>() &&& ~~~runnable) = 0 && (Contract.Result<int>() &&& (1 <<< worker)) = 0)
    Contract.Ensures(Contract.Result<int>() = -1 ||
        Contract.Result<int>() = (if reduce then runnable &&& (sleeping ||| ((1 <<< worker) - 1)) else 0))
    if ScheduleSteps.Pruned runnable sleeping then -1
    else WorkerRules.SuccessorCandidates runnable sleeping worker reduce

[<Pure>]
let Defer sleeping worker independent candidates =
    Contract.Requires(sleeping >= 0 && sleeping <= 15)
    Contract.Requires(worker >= 0 && worker < 4)
    Contract.Requires(candidates >= 0 && candidates <= 15)
    Contract.Requires((sleeping &&& ~~~candidates) = 0 && WorkerRules.ContainsWorker candidates worker)
    Contract.Ensures(Contract.Result<int>() = (if independent then sleeping ||| (1 <<< worker) else sleeping))
    Contract.Ensures(Contract.Result<int>() >= 0 && (Contract.Result<int>() &&& ~~~candidates) = 0)
    ScheduleSteps.NextSleep sleeping worker independent
