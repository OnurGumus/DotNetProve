namespace DotNetProve.Core

open System

[<Struct; RequireQualifiedAccess>]
type WorkerStep =
    | Finished
    | Local
    | Shared
    | Waiting of Gate: int * Owner: int

[<Struct; RequireQualifiedAccess>]
type ScheduleChoice =
    | Stuck
    | Pruned
    | Deadlock of CycleStart: int
    | RunLocal of Index: int
    | Explore of Runnable: int

module Scheduler =
    let private owner (steps: ReadOnlySpan<WorkerStep>) i =
        if i >= steps.Length then -1
        else
            match steps[i] with
            | WorkerStep.Waiting (_, worker) -> worker
            | WorkerStep.Finished | WorkerStep.Local | WorkerStep.Shared -> -1

    // Start with the first worker whose chain reaches a cycle. Report
    // the repeated worker, omitting any prefix leading into the cycle.
    let private firstCycle (steps: ReadOnlySpan<WorkerStep>) =
        let a, b, c, d = owner steps 0, owner steps 1, owner steps 2, owner steps 3
        let rec search i =
            if i = ScheduleReduction.MaxWorkers then -1
            else
                let repeated = WaitGraph.CycleStart i a b c d
                if repeated >= 0 then repeated else search (i + 1)
        search 0

    let rec private scan (steps: ReadOnlySpan<WorkerStep>) i local runnable blocked =
        if i = steps.Length then struct (local, runnable, blocked)
        else
            match steps[i] with
            | WorkerStep.Finished -> scan steps (i + 1) local runnable blocked
            | WorkerStep.Waiting _ -> scan steps (i + 1) local runnable (blocked + 1)
            | WorkerStep.Local -> scan steps (i + 1) (ScheduleSteps.FirstLocal local i) runnable blocked
            | WorkerStep.Shared -> scan steps (i + 1) local (WorkerRules.IncludeWorker runnable i) blocked

    // An unrelated worker cannot break a monitor cycle. Check every wait
    // before giving local steps priority or pruning a sleeping schedule.
    let Choose (steps: ReadOnlySpan<WorkerStep>) sleeping =
        let struct (local, runnable, blocked) = scan steps 0 -1 0 0
        let cycle = if WaitGraph.CanCycle steps.Length blocked then firstCycle steps else -1
        if cycle >= 0 then ScheduleChoice.Deadlock cycle
        elif local >= 0 then ScheduleChoice.RunLocal local
        elif runnable = 0 then ScheduleChoice.Stuck
        elif ScheduleSteps.Pruned runnable sleeping then ScheduleChoice.Pruned
        else ScheduleChoice.Explore runnable
