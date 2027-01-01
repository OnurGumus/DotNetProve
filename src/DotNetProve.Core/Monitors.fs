namespace DotNetProve.Core

open System
open System.Diagnostics.CodeAnalysis

[<Struct; RequireQualifiedAccess>]
type MonitorCall =
    | Unsupported
    | Enter of WithFlag: bool
    | TryEnter of WithFlag: bool
    | Exit
    | CheckOwner

    static member Decode([<AllowNull>] signature: string) =
        match signature with
        | "System.Threading.Monitor::Enter(Object)Void" -> MonitorCall.Enter false
        | "System.Threading.Monitor::Enter(Object,Boolean&)Void" -> MonitorCall.Enter true
        | "System.Threading.Monitor::TryEnter(Object)Boolean" -> MonitorCall.TryEnter false
        | "System.Threading.Monitor::TryEnter(Object,Boolean&)Void" -> MonitorCall.TryEnter true
        | "System.Threading.Monitor::Exit(Object)Void" -> MonitorCall.Exit
        | "System.Threading.Monitor::IsEntered(Object)Boolean" -> MonitorCall.CheckOwner
        | _ -> MonitorCall.Unsupported

    member call.WritesFlag =
        match call with
        | MonitorCall.Enter flag | MonitorCall.TryEnter flag -> flag
        | _ -> false

    // TryEnter must execute and report failure even when another worker
    // owns the gate. Missing operands need a diagnostic at the call site.
    member call.BlockingGate(stackCount) =
        match call with
        | MonitorCall.Enter flag ->
            let index = WaitGraph.GateIndex stackCount flag
            if index < 0 then Nullable() else Nullable index
        | _ -> Nullable()

    member call.ReturnsSuccess =
        match call with
        | MonitorCall.TryEnter false -> true
        | _ -> false

[<Struct; RequireQualifiedAccess>]
type MonitorEffect =
    | Acquired
    | Unavailable
    | Blocked
    | Released
    | InvalidExit
    | Ownership of Mine: bool

[<Struct>]
type HeldMonitor = { Gate: int; Depth: int }

[<Struct>]
type private Hold = { Owner: int; Depth: int }

// Only positive depths have entries. Each transition returns a new snapshot
// so an acquisition on one schedule cannot change its siblings.
[<NoComparison>]
type MonitorState =
    private { Holds: Map<int, Hold> }

    static member Empty = { Holds = Map.empty }

    member state.HeldBy(worker) =
        state.Holds
        |> Map.tryPick (fun gate held ->
            if held.Owner = worker then Some { Gate = gate; Depth = held.Depth } else None)
        |> Option.toNullable

    member state.WaitingOn(gate, worker) =
        match Map.tryFind gate state.Holds with
        | Some held when WaitGraph.BlockingOwner held.Owner worker >= 0 ->
            Nullable (WorkerStep.Waiting(gate, held.Owner))
        | _ -> Nullable()

    member state.Step(call, gate, worker) =
        if worker < 0 || worker >= ScheduleReduction.MaxWorkers then
            invalidArg (nameof worker) "Invalid monitor worker."
        let struct (owner, depth) =
            match Map.tryFind gate state.Holds with
            | Some held -> struct (held.Owner, held.Depth)
            | None -> struct (-1, 0)
        let hold n = { Holds = Map.add gate { Owner = worker; Depth = n } state.Holds }
        match call with
        | MonitorCall.Enter _ | MonitorCall.TryEnter _ ->
            match WaitGraph.Enter owner worker depth with
            | -1 when call.IsEnter -> struct (state, MonitorEffect.Blocked)
            | -1 -> struct (state, MonitorEffect.Unavailable)
            | n -> struct (hold n, MonitorEffect.Acquired)
        | MonitorCall.Exit ->
            match WaitGraph.Release owner worker depth with
            | -1 -> struct (state, MonitorEffect.InvalidExit)
            | 0 -> struct ({ Holds = Map.remove gate state.Holds }, MonitorEffect.Released)
            | n -> struct (hold n, MonitorEffect.Released)
        | MonitorCall.CheckOwner -> struct (state, MonitorEffect.Ownership (owner = worker))
        | MonitorCall.Unsupported -> invalidArg (nameof call) "Unsupported Monitor overload."
