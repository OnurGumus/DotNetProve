module DotNetProve.Core.WaitGraph

open System.Diagnostics.Contracts
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// A blocked worker has one outgoing edge. Minus one marks a runnable or absent worker.
[<Pure; NoCompilerInlining>]
let Owner worker a b c d =
    Contract.Requires(a >= -1 && a < 4)
    Contract.Requires(b >= -1 && b < 4)
    Contract.Requires(c >= -1 && c < 4)
    Contract.Requires(d >= -1 && d < 4)
    Contract.Ensures(Contract.Result<int>() >= -1 && Contract.Result<int>() < 4)
    Contract.Ensures(Contract.Result<int>() =
        (if worker = 0 then a elif worker = 1 then b elif worker = 2 then c elif worker = 3 then d else -1))
    match worker with
    | 0 -> a
    | 1 -> b
    | 2 -> c
    | 3 -> d
    | _ -> -1

// A four-worker chain has either stopped or repeated a worker by the
// fourth edge. Compare positions in the contract and use masks in the walk.
[<Pure; NoCompilerInlining>]
let internal firstRepeat start first second third fourth =
    Contract.Requires(start >= 0 && start < 4)
    Contract.Requires(first >= -1 && first < 4)
    Contract.Requires(second >= -1 && second < 4)
    Contract.Requires(third >= -1 && third < 4)
    Contract.Requires(fourth >= -1 && fourth < 4)
    Contract.Ensures(Contract.Result<int>() =
        (if first < 0 || second < 0 || third < 0 || fourth < 0 then -1
         elif first = start then first
         elif second = start || second = first then second
         elif third = start || third = first || third = second then third
         else fourth))

    if first < 0 || second < 0 || third < 0 || fourth < 0 then -1
    else
        let seen = WorkerRules.IncludeWorker 0 start
        if not (ScheduleSteps.FollowWait second seen first) then first
        else
            let seen = WorkerRules.IncludeWorker seen first
            if not (ScheduleSteps.FollowWait third seen second) then second
            else
                let seen = WorkerRules.IncludeWorker seen second
                if ScheduleSteps.FollowWait fourth seen third then fourth else third

[<Pure>]
let CycleStart start a b c d =
    Contract.Requires(start >= 0 && start < 4)
    Contract.Requires(a >= -1 && a < 4)
    Contract.Requires(b >= -1 && b < 4)
    Contract.Requires(c >= -1 && c < 4)
    Contract.Requires(d >= -1 && d < 4)
    Contract.Ensures(Contract.Result<int>() >= -1 && Contract.Result<int>() < 4)
    Contract.Ensures((Contract.Result<int>() = -1) =
        (Owner (Owner (Owner (Owner start a b c d) a b c d) a b c d) a b c d = -1))
    // Start at the first repeated worker, even when a later member of the
    // same cycle would also close the diagnostic walk.
    Contract.Ensures(Contract.Result<int>() < 0 ||
        Contract.Result<int>() = firstRepeat start
            (Owner start a b c d)
            (Owner (Owner start a b c d) a b c d)
            (Owner (Owner (Owner start a b c d) a b c d) a b c d)
            (Owner (Owner (Owner (Owner start a b c d) a b c d) a b c d) a b c d))

    let first = Owner start a b c d
    let second = Owner first a b c d
    let third = Owner second a b c d
    let fourth = Owner third a b c d
    firstRepeat start first second third fourth

// Use delegate order, even when the first chain starts outside the cycle.
// Each argument is the first repeated worker from one chain, or -1.
[<Pure>]
let FirstCycle fromA fromB fromC fromD =
    Contract.Requires(fromA >= -1 && fromA < 4)
    Contract.Requires(fromB >= -1 && fromB < 4)
    Contract.Requires(fromC >= -1 && fromC < 4)
    Contract.Requires(fromD >= -1 && fromD < 4)
    Contract.Ensures(Contract.Result<int>() =
        (if fromA >= 0 then fromA elif fromB >= 0 then fromB elif fromC >= 0 then fromC else fromD))
    match fromA, fromB, fromC with
    | -1, -1, -1 -> fromD
    | -1, -1, _ -> fromC
    | -1, _, _ -> fromB
    | _ -> fromA

[<Pure>]
let CanCycle workers blocked =
    Contract.Ensures(Contract.Result<bool>() = (workers >= 2 && workers <= 4 && blocked >= 2 && blocked <= workers))
    ScheduleReduction.ValidWorkers workers false && blocked >= 2 && blocked <= workers

[<Pure>]
let BlockingOwner owner worker =
    Contract.Ensures(Contract.Result<int>() =
        (if worker >= 0 && worker < 4 && owner >= 0 && owner < 4 && owner <> worker then owner else -1))
    if uint32 worker >= 4u || uint32 owner >= 4u then -1
    elif ScheduleSteps.WaitsForOwner owner worker then owner
    else -1

[<Pure>]
let GateIndex stack taken =
    Contract.Ensures(
        if taken then Contract.Result<int>() = (if stack < 2 then -1 else stack - 2)
        else Contract.Result<int>() = (if stack < 1 then -1 else stack - 1))
    Contract.Ensures(Contract.Result<int>() = -1 || Contract.Result<int>() >= 0 && Contract.Result<int>() < stack)
    if stack < 0 then -1 else WorkerRules.ArgumentStart stack (if taken then 2 else 1)

[<Pure; NoCompilerInlining>]
let Release owner worker depth =
    Contract.Requires(owner >= -1 && owner < 4)
    Contract.Requires(worker >= 0 && worker < 4)
    Contract.Requires(depth >= 0 && (owner = -1) = (depth = 0))
    Contract.Ensures(Contract.Result<int>() = (if worker = owner then depth - 1 else -1))
    Contract.Ensures((Contract.Result<int>() > 0) = (owner = worker && depth >= 2))
    ScheduleSteps.MonitorDepth owner worker depth false

// Releasing an acquired gate must restore its previous recursion depth.
[<Pure>]
let Enter owner worker depth =
    Contract.Requires(owner >= -1 && owner < 4)
    Contract.Requires(worker >= 0 && worker < 4)
    Contract.Requires(depth >= 0 && depth < System.Int32.MaxValue && (owner = -1) = (depth = 0))
    Contract.Ensures(Contract.Result<int>() = (if owner = -1 || owner = worker then depth + 1 else -1))
    Contract.Ensures(Contract.Result<int>() <= 0 || Release worker worker (Contract.Result<int>()) = depth)
    ScheduleSteps.MonitorDepth owner worker depth true
