namespace DotNetProve.Core

open System
open System.Collections.Generic
open System.Collections.Immutable
open System.Linq
open System.Runtime.CompilerServices

type MonitorHold = { Worker: int; Depth: int }

[<Struct; RequireQualifiedAccess; NoEquality; NoComparison>]
type FrameKind<'Value when 'Value : null> =
    | Synchronous
    | Async of Phase: AsyncPhase<'Value> * Fields: ImmutableDictionary<string, 'Value>

// A borrowed view of a saved frame. Resume replaces its path and memory
// with the shared versions, so neither belongs to the frame comparison.
[<Struct; NoEquality; NoComparison>]
type FrameView<'Frame, 'Value when 'Frame : null and 'Value : null> =
    { Code: obj
      Parent: 'Frame voption
      Pc: int
      BackEdges: int
      Args: 'Value array
      Locals: 'Value array
      Stack: List<'Value>
      Finally: ImmutableStack<int>
      Kind: FrameKind<'Value> }

// Only keep what can affect the remaining execution. Witness history
// stays on the pending schedule and never enters the visited set.
[<Struct; NoEquality; NoComparison>]
type ScheduleKey<'Frame, 'Value, 'Path when 'Frame : null and 'Value : null> =
    { Spec: 'Frame
      Sleeping: int
      Path: 'Path
      Memory: ImmutableDictionary<int, string>
      Locks: ImmutableDictionary<int, MonitorHold>
      Workers: ImmutableArray<Worker<'Frame, 'Value>> }

type ScheduleComparer<'Frame, 'Value, 'Path when 'Frame : null and 'Value : null>
    (view: Func<'Frame, FrameView<'Frame, 'Value>>) =

    let sameMap (a: ImmutableDictionary<_, 'T>) (b: ImmutableDictionary<_, 'T>) =
        obj.ReferenceEquals(a, b) ||
        (a.Count = b.Count &&
         a |> Seq.forall (fun pair ->
            match b.TryGetValue pair.Key with
            | true, value -> EqualityComparer<'T>.Default.Equals(pair.Value, value)
            | false, _ -> false))

    let sameKind a b =
        match a, b with
        | FrameKind.Synchronous, FrameKind.Synchronous -> true
        | FrameKind.Async (phase, fields), FrameKind.Async (other, saved) ->
            EqualityComparer<AsyncPhase<'Value>>.Default.Equals(phase, other) && sameMap fields saved
        | _ -> false

    let rec sameFrame a b =
        if obj.ReferenceEquals(a, b) then true
        else
            let x, y = view.Invoke a, view.Invoke b
            obj.ReferenceEquals(x.Code, y.Code) && x.Pc = y.Pc && x.BackEdges = y.BackEdges &&
            sameKind x.Kind y.Kind && x.Args.SequenceEqual(y.Args) &&
            x.Locals.SequenceEqual(y.Locals) && x.Stack.SequenceEqual(y.Stack) &&
            x.Finally.SequenceEqual(y.Finally) &&
            match x.Parent, y.Parent with
            | ValueNone, ValueNone -> true
            | ValueSome p, ValueSome q -> sameFrame p q
            | _ -> false

    interface IEqualityComparer<ScheduleKey<'Frame, 'Value, 'Path>> with
        member _.Equals(x, y) =
            obj.ReferenceEquals(x.Spec, y.Spec) && x.Sleeping = y.Sleeping &&
            EqualityComparer<'Path>.Default.Equals(x.Path, y.Path) &&
            sameMap x.Memory y.Memory && sameMap x.Locks y.Locks &&
            Workers.same sameFrame x.Workers y.Workers

        member _.GetHashCode(s) =
            // Equal maps can have different enumeration orders.
            let mutable memory = 0
            for pair in s.Memory do
                memory <- memory ^^^ HashCode.Combine(pair.Key, pair.Value)
            let mutable hash = HashCode.Combine(RuntimeHelpers.GetHashCode s.Spec, s.Sleeping, s.Path, memory)
            for worker in s.Workers do
                if worker.Done then hash <- HashCode.Combine(hash, worker.Result)
                else
                    let frame = view.Invoke(worker.RequireActive())
                    hash <- HashCode.Combine(hash, frame.Pc, frame.BackEdges)
            hash
