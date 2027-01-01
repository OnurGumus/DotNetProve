module DotNetProve.Core.WorkerRules

open System.Diagnostics.Contracts
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// Bit i represents worker i. There are at most four workers.
[<Pure; NoCompilerInlining>]
let IncludeWorker mask worker =
    Contract.Requires(mask >= 0 && mask <= 15)
    Contract.Requires(worker >= 0 && worker < 4)
    Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= 15)
    Contract.Ensures((Contract.Result<int>() &&& mask) = mask)
    Contract.Ensures((Contract.Result<int>() &&& (1 <<< worker)) <> 0)
    Contract.Ensures((Contract.Result<int>() ^^^ mask) = 0 || (Contract.Result<int>() ^^^ mask) = (1 <<< worker))
    mask ||| (1 <<< worker)

[<Pure; NoCompilerInlining>]
let ContainsWorker mask worker =
    Contract.Requires(mask >= 0 && mask <= 15)
    Contract.Requires(worker >= 0 && worker < 4)
    Contract.Ensures(Contract.Result<bool>() = (((mask >>> worker) &&& 1) = 1))
    (mask &&& (1 <<< worker)) <> 0

// A negative result excludes this worker. Zero permits it with no candidates.
[<Pure; NoCompilerInlining>]
let SuccessorCandidates runnable sleeping worker reduce =
    Contract.Requires(runnable >= 0 && runnable <= 15)
    Contract.Requires(sleeping >= 0 && sleeping <= 15)
    Contract.Requires(worker >= 0 && worker < 4)
    Contract.Ensures((Contract.Result<int>() = -1) =
        ((runnable &&& (1 <<< worker)) = 0 || (sleeping &&& (1 <<< worker)) <> 0))
    Contract.Ensures(Contract.Result<int>() = -1 ||
        Contract.Result<int>() = (if reduce then runnable &&& (sleeping ||| ((1 <<< worker) - 1)) else 0))
    Contract.Ensures(Contract.Result<int>() = -1 ||
        (Contract.Result<int>() >= 0 && Contract.Result<int>() <= 15 && (Contract.Result<int>() &&& (1 <<< worker)) = 0))
    let eligible = ScheduleReduction.Eligible runnable sleeping
    if not (ContainsWorker eligible worker) then -1
    elif reduce then ScheduleReduction.SleepCandidates runnable sleeping worker
    else 0

// Enter is reentrant. A blocked worker never changes the owner.
[<Pure; NoCompilerInlining>]
let AcquireDepth owner worker depth =
    Contract.Requires(owner >= -1 && owner < 4)
    Contract.Requires(worker >= 0 && worker < 4)
    Contract.Requires(depth >= 0 && depth < System.Int32.MaxValue && (depth = 0) = (owner = -1))
    Contract.Ensures((Contract.Result<int>() = -1) = (depth > 0 && owner <> worker))
    Contract.Ensures(Contract.Result<int>() = -1 || (Contract.Result<int>() > 0 && Contract.Result<int>() - 1 = depth))
    if ScheduleReduction.CanAcquire owner worker then depth + 1 else -1

[<Pure; NoCompilerInlining>]
let RunFinally cleanup (source: int) (target: int) offset length =
    Contract.Requires(offset >= 0 && length >= 0)
    Contract.Ensures(Contract.Result<bool>() =
        (cleanup && source >= offset && int64 source < int64 offset + int64 length &&
         not (target >= offset && int64 target < int64 offset + int64 length)))
    cleanup && ScheduleReduction.ExitsRegion source target offset length

// A missing receiver or operand is never a valid index.
[<Pure; NoCompilerInlining>]
let ArgumentStart stack count =
    Contract.Requires(stack >= 0)
    Contract.Ensures((Contract.Result<int>() = -1) = (count <= 0 || count > stack))
    Contract.Ensures(Contract.Result<int>() = -1 || Contract.Result<int>() >= 0 && Contract.Result<int>() < stack &&
        int64 (Contract.Result<int>()) + int64 count = int64 stack)
    if count > 0 && count <= stack then stack - count else -1

[<Pure>]
let SpecSignature instance methodArity ownerArity boolean =
    Contract.Ensures(Contract.Result<bool>() = not (instance || not boolean || methodArity <> 0 || ownerArity <> 0))
    boolean && CandidateRules.Comparison instance methodArity ownerArity

[<Pure>]
let InlineWorker methodArity ownerArity task (result: string) synchronized =
    Contract.Requires(not (isNull result))
    Contract.Ensures(Contract.Result<bool>() =
        not (methodArity <> 0 || ownerArity <> 0 || synchronized ||
             not task && result <> "Boolean" && result <> "Int32" && result <> "Int64" && result <> "IntPtr" &&
             result <> "Void" && result <> "Microsoft.FSharp.Core.Unit"))
    methodArity = 0 && ownerArity = 0 && not synchronized &&
        (task || match result with
                 | "Boolean" | "Int32" | "Int64" | "IntPtr" | "Void" | "Microsoft.FSharp.Core.Unit" -> true
                 | _ -> false)

[<Pure>]
let Complete paths obligations entries =
    Contract.Ensures(Contract.Result<bool>() = not (paths = 0 && obligations = 0 && entries = 0))
    paths <> 0 || obligations <> 0 || entries <> 0

[<Pure>]
let ConcreteExecution statics summaries bounded quantifiers loopValues loopMemory =
    Contract.Ensures(Contract.Result<bool>() =
        not (bounded || statics <> 0 || summaries <> 0 || quantifiers <> 0 || loopValues <> 0 || loopMemory <> 0))
    statics = 0 && summaries = 0 && not bounded && quantifiers = 0 && loopValues = 0 && loopMemory = 0

[<Pure>]
let WorkerCall typeArgs methodArgs marker dynamicDispatch =
    Contract.Ensures(Contract.Result<bool>() = not (marker || dynamicDispatch || methodArgs <> 0 || typeArgs <> 0))
    methodArgs = 0 && typeArgs = 0 && not marker && not dynamicDispatch

[<Pure; NoCompilerInlining>]
let SynchronizationSignature instance methods types =
    Contract.Ensures(Contract.Result<bool>() = not (instance || methods <> 0 || types <> 0))
    not instance && methods = 0 && types = 0

[<Pure; NoCompilerInlining>]
let AtomicOperation (name: string) =
    Contract.Requires(not (isNull name))
    Contract.Ensures((Contract.Result<string>() = "Increment") =
        (name = "Increment(Int32&)Int32" || name = "Increment(Int64&)Int64"))
    Contract.Ensures((Contract.Result<string>() = "Decrement") =
        (name = "Decrement(Int32&)Int32" || name = "Decrement(Int64&)Int64"))
    Contract.Ensures((Contract.Result<string>() = "Add") =
        (name = "Add(Int32&,Int32)Int32" || name = "Add(Int64&,Int64)Int64"))
    Contract.Ensures((Contract.Result<string>() = "Exchange") =
        (name = "Exchange(Int32&,Int32)Int32" || name = "Exchange(Int64&,Int64)Int64" || name = "Exchange(IntPtr&,IntPtr)IntPtr"))
    Contract.Ensures((Contract.Result<string>() = "CompareExchange") =
        (name = "CompareExchange(Int32&,Int32,Int32)Int32" || name = "CompareExchange(Int64&,Int64,Int64)Int64" || name = "CompareExchange(IntPtr&,IntPtr,IntPtr)IntPtr"))
    Contract.Ensures((Contract.Result<string>() = "And") =
        (name = "And(Int32&,Int32)Int32" || name = "And(Int64&,Int64)Int64"))
    Contract.Ensures((Contract.Result<string>() = "Or") =
        (name = "Or(Int32&,Int32)Int32" || name = "Or(Int64&,Int64)Int64"))
    Contract.Ensures((Contract.Result<string>() = "Read") =
        (name = "Read(Int64&)Int64"))
    Contract.Ensures(
        match name with
        | "Increment(Int32&)Int32" | "Increment(Int64&)Int64"
        | "Decrement(Int32&)Int32" | "Decrement(Int64&)Int64"
        | "Add(Int32&,Int32)Int32" | "Add(Int64&,Int64)Int64"
        | "Exchange(Int32&,Int32)Int32" | "Exchange(Int64&,Int64)Int64"
        | "Exchange(IntPtr&,IntPtr)IntPtr" | "CompareExchange(Int32&,Int32,Int32)Int32"
        | "CompareExchange(Int64&,Int64,Int64)Int64" | "CompareExchange(IntPtr&,IntPtr,IntPtr)IntPtr"
        | "And(Int32&,Int32)Int32" | "And(Int64&,Int64)Int64"
        | "Or(Int32&,Int32)Int32" | "Or(Int64&,Int64)Int64"
        | "Read(Int64&)Int64" -> Contract.Result<string>() <> ""
        | _ -> Contract.Result<string>() = "")
    match name with
    | "Increment(Int32&)Int32" | "Increment(Int64&)Int64" -> "Increment"
    | "Decrement(Int32&)Int32" | "Decrement(Int64&)Int64" -> "Decrement"
    | "Add(Int32&,Int32)Int32" | "Add(Int64&,Int64)Int64" -> "Add"
    | "Exchange(Int32&,Int32)Int32" | "Exchange(Int64&,Int64)Int64" | "Exchange(IntPtr&,IntPtr)IntPtr" -> "Exchange"
    | "CompareExchange(Int32&,Int32,Int32)Int32" | "CompareExchange(Int64&,Int64,Int64)Int64" | "CompareExchange(IntPtr&,IntPtr,IntPtr)IntPtr" -> "CompareExchange"
    | "And(Int32&,Int32)Int32" | "And(Int64&,Int64)Int64" -> "And"
    | "Or(Int32&,Int32)Int32" | "Or(Int64&,Int64)Int64" -> "Or"
    | "Read(Int64&)Int64" -> "Read"
    | _ -> ""

// Exchange, CompareExchange, And and Or return the previous value.
[<Pure; NoCompilerInlining>]
let ReturnsUpdated (name: string) =
    Contract.Requires(not (isNull name))
    Contract.Ensures(Contract.Result<bool>() = (name = "Add" || name = "Decrement" || name = "Increment"))
    match name with
    | "Increment" | "Decrement" | "Add" -> true
    | _ -> false
