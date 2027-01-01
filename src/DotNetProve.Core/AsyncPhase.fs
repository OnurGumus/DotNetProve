namespace DotNetProve.Core

open System

// A suspended MoveNext must return before another builder call is legal.
// Only concurrent execution exposes the intervening resume as a trace step.
[<Struct; NoComparison>]
type AsyncPhase<'T when 'T : null> =
    private
    | Running // The zero-initialized struct starts here.
    | Yielding
    | Resuming
    | Completed of result: 'T

    member phase.CanRun = phase.IsRunning
    member phase.NeedsResume = phase.IsResuming

    member phase.Result =
        match phase with
        | Completed value -> value
        | Running | Yielding | Resuming -> null

    member private phase.BuilderReady builder =
        ScheduleSteps.BuilderReady builder (phase.IsYielding || phase.IsResuming) phase.IsCompleted

    member phase.TrySuspend builder : Nullable<AsyncPhase<'T>> =
        if phase.BuilderReady builder then Nullable Yielding else Nullable()

    member phase.TryComplete(builder, result: 'T) =
        if phase.BuilderReady builder && not (isNull result) then Nullable (Completed result)
        else Nullable()

    member phase.TryReturnFromYield(concurrent: bool) : Nullable<AsyncPhase<'T>> =
        match phase with
        | Yielding -> Nullable (if concurrent then Resuming else Running)
        | Running | Resuming | Completed _ -> Nullable()

    member phase.TryResume() : Nullable<AsyncPhase<'T>> =
        match phase with
        | Resuming -> Nullable Running
        | Running | Yielding | Completed _ -> Nullable()
