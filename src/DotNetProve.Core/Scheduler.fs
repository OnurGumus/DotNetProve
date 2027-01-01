namespace DotNetProve.Core

open System

[<Struct; RequireQualifiedAccess>]
type WorkerStep =
    | Finished
    | Local
    | Shared
    | Waiting of Gate: int * Owner: int

    member step.WaitOwner =
        match step with
        | WorkerStep.Waiting (_, worker) -> worker
        | WorkerStep.Finished | WorkerStep.Local | WorkerStep.Shared -> -1

[<Struct; RequireQualifiedAccess>]
type ScheduleChoice =
    | Stuck
    | Pruned
    | Deadlock of CycleStart: int
    | RunLocal of Index: int
    | Explore of Runnable: int

module Scheduler =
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
        let cycle =
            if WaitGraph.CanCycle steps.Length blocked then
                let a, b = steps[0].WaitOwner, steps[1].WaitOwner
                let c = if steps.Length > 2 then steps[2].WaitOwner else -1
                let d = if steps.Length > 3 then steps[3].WaitOwner else -1
                let cycleFrom start = WaitGraph.CycleStart start a b c d
                WaitGraph.FirstCycle (cycleFrom 0) (cycleFrom 1) (cycleFrom 2) (cycleFrom 3)
            else -1
        if cycle >= 0 then ScheduleChoice.Deadlock cycle
        elif local >= 0 then ScheduleChoice.RunLocal local
        elif runnable = 0 then ScheduleChoice.Stuck
        elif ScheduleSteps.Pruned runnable sleeping then ScheduleChoice.Pruned
        else ScheduleChoice.Explore runnable
