namespace DotNetProve.Core

open System
open System.Collections.Generic
open System.Collections.Immutable
open System.Diagnostics.CodeAnalysis

// The default struct represents a finished void worker. Only an active
// worker has a continuation, and only a finished worker can have a result.
[<Struct; NoEquality; NoComparison>]
type Worker<'Frame, 'Result when 'Frame : null and 'Result : null> =
    private
    | Finished of result: 'Result voption
    | Running of frame: 'Frame

    static member Start(frame: 'Frame) : Worker<'Frame, 'Result> =
        if isNull frame then nullArg (nameof frame)
        Running frame

    static member Finish([<AllowNull>] result: 'Result) : Worker<'Frame, 'Result> =
        Finished (ValueOption.ofObj result)

    [<MaybeNull>]
    member worker.Active =
        match worker with
        | Running frame -> frame
        | Finished _ -> null

    [<MaybeNull>]
    member worker.Result =
        match worker with
        | Running _ -> null
        | Finished result -> ValueOption.toObj result

    member worker.RequireActive() =
        match worker with
        | Running frame -> frame
        | Finished _ -> invalidOp "Cannot schedule a finished worker."

    member worker.Done = worker.IsFinished

module Workers =
    let internal same sameFrame (a: ImmutableArray<Worker<_, 'T>>) (b: ImmutableArray<Worker<_, 'T>>) =
        let rec loop i =
            if i = a.Length then true
            else
                match a[i], b[i] with
                | Running x, Running y -> sameFrame x y && loop (i + 1)
                | Finished ValueNone, Finished ValueNone -> loop (i + 1)
                | Finished (ValueSome x), Finished (ValueSome y) ->
                    EqualityComparer<'T>.Default.Equals(x, y) && loop (i + 1)
                | _ -> false
        a.Length = b.Length && loop 0

    let AllFinished (workers: ImmutableArray<Worker<_, _>>) =
        let rec loop i =
            i = workers.Length || workers[i].Done && loop (i + 1)
        loop 0

    // The tuple follows delegate order, regardless of completion order.
    // A void worker is legal for actions but cannot fill a tuple slot.
    let TryCollectResults (workers: ImmutableArray<Worker<'Frame, 'Result>>) =
        let results = ImmutableArray.CreateBuilder<'Result>(workers.Length)
        for worker in workers do
            match worker with
            | Finished (ValueSome value) -> results.Add(value)
            | Finished ValueNone | Running _ -> ()
        if results.Count = workers.Length then Nullable(results.MoveToImmutable())
        else Nullable()
