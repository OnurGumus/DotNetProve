module Outbox

open System

// A write is checked against a ledger of earlier ones, then waits in a queue
// of two. The hash only feeds an equality test, so it can stay opaque.
// It must return for every input, a null body included.
[<OpaqueDeterministic; System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let hash (body: string) =
    System.Text.Encoding.UTF8.GetBytes(if isNull body then "" else body)
    |> System.Security.Cryptography.SHA256.HashData
    |> Convert.ToHexString

type Request = { Id: string; Body: string; At: DateTimeOffset }
type Ledger = { Last: DateTimeOffset option; Seen: Map<string, string> }
type Decision = Fresh | Replay | Mismatch | TooOld

let admit (ledger: Ledger) (r: Request) =
    match ledger.Last with
    | Some t when r.At <= t -> TooOld
    | _ ->
        match Map.tryFind r.Id ledger.Seen with
        | Some h -> if h = hash r.Body then Replay else Mismatch
        | None -> Fresh

type State = { Ledger: Ledger; First: Request option; Second: Request option; Failed: bool; Replayed: bool; Retried: bool }
type Command =
    | Submit of string * string * DateTimeOffset
    | DropFail
    | DropOk

let initial () =
    { Ledger = { Last = None; Seen = Map.empty }; First = None; Second = None; Failed = false; Replayed = false; Retried = false }

let step state command =
    match command with
    | Submit (id, body, at) ->
        let r = { Id = id; Body = body; At = at }
        match admit state.Ledger r with
        | Fresh ->
            let ledger = { Last = Some at; Seen = state.Ledger.Seen.Add(id, hash body) }
            match state.First, state.Second with
            | None, _ -> { state with Ledger = ledger; First = Some r }
            | Some _, None -> { state with Ledger = ledger; Second = Some r }
            | _ -> state
        | Replay -> { state with Replayed = true }
        | _ -> state
    | DropFail -> if state.First.IsSome then { state with Failed = true } else state
    | DropOk -> { state with First = state.Second; Second = None; Retried = state.Failed && state.Second.IsSome }

[<StateMachine(nameof step, nameof initial)>]
let secondNeedsFirst state = state.Second.IsNone || state.First.IsSome

[<StateMachine(nameof step, nameof initial)>]
let queuedHasTime state = (state.First.IsNone && state.Second.IsNone) || state.Ledger.Last.IsSome

[<StateMachine(nameof step, nameof initial)>]
let failureStays (before: State) (_: Command) (after: State) = not before.Failed || after.Failed

[<Reachable(nameof step, nameof initial)>]
let canFail state = state.Failed

// The same request twice is a replay for every hash.
[<Reachable(nameof step, nameof initial)>]
let canReplay state = state.Replayed

// Needs four commands, with two requests in the queue.
[<Reachable(nameof step, nameof initial)>]
let canRetry state = state.Retried

// Shown with small values when the caller asks for them, times included.
[<ProveFails>]
let shortDelay (delay: TimeSpan) (retries: int) = delay.Ticks < 1L || retries < 1
