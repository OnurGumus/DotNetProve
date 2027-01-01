module Reservation

type Action<'event> = PersistEvent of 'event | DeferEvent of 'event | IgnoreEvent | UnhandledEvent
type Command = Reserve of int
type Event = Reserved of int | Unavailable
type State = { Owner: int option }

let initial () = { Owner = None }

let decide (Reserve id) state =
    match state.Owner with
    | None -> PersistEvent (Reserved id)
    | Some owner when owner = id -> DeferEvent (Reserved id)
    | Some _ -> DeferEvent Unavailable

let fold event state =
    match event with
    | Reserved id -> { Owner = Some id }
    | Unavailable -> state

[<Aggregate(nameof decide, nameof fold, nameof initial)>]
let neutral (before: State) (_: Command) (action: Action<Event>) (after: State) =
    match action with
    | DeferEvent _ -> before = after
    | PersistEvent _ -> true
    | _ -> false

[<Aggregate(nameof decide, nameof fold, nameof initial)>]
let reserveOnce (before: State) (Reserve id) (action: Action<Event>) (after: State) =
    match before.Owner, action, after.Owner with
    | None, PersistEvent (Reserved who), Some owner -> id = who && owner = id
    | Some old, DeferEvent (Reserved who), Some owner -> old = id && who = id && old = owner
    | Some old, DeferEvent Unavailable, Some owner -> old <> id && old = owner
    | _ -> false

let duplicate (Reserve id) (_state: State) = PersistEvent (Reserved id)

[<Aggregate(nameof duplicate, nameof fold, nameof initial)>]
let noDuplicate (before: State) (_: Command) (action: Action<Event>) (_: State) =
    match action with
    | PersistEvent _ -> before.Owner.IsNone
    | _ -> true

let brokenFold event state =
    match event with
    | Unavailable -> initial ()
    | _ -> fold event state

[<Aggregate(nameof decide, nameof brokenFold, nameof initial)>]
let noLostOwner (before: State) (_: Command) (action: Action<Event>) (after: State) =
    match action with
    | DeferEvent _ -> before.Owner.IsSome = after.Owner.IsSome
    | _ -> true

[<Aggregate(nameof decide, nameof fold, nameof initial)>]
let mustBeReserved (state: State) = state.Owner.IsSome

[<Aggregate(nameof decide, "missing", nameof initial)>]
let missingFold (_: State) = true

module Publication =
    type Phase = Waiting of string | Finished of string
    type Document = { Progress: Phase option }
    type Request = Publish of string | Finish of string
    type Reply = Started of string | Completed of string | Rejected
    type CommandEnvelope<'a> = { CommandDetails: 'a; Time: int }
    type EventEnvelope<'a> = { EventDetails: 'a; Version: int }
    type Decision = PersistEvent of Reply | DeferEvent of Reply | Ignore
    let start = { Progress = None }

    let decide command state =
        match command.CommandDetails, state.Progress with
        | Publish key, None when not (System.String.IsNullOrWhiteSpace key) -> PersistEvent (Started key)
        | Finish key, Some (Waiting current) when current = key -> PersistEvent (Completed key)
        | _ -> DeferEvent Rejected

    let fold event state =
        match event.EventDetails with
        | Started key -> { Progress = Some (Waiting key) }
        | Completed key -> { Progress = Some (Finished key) }
        | Rejected -> state

    [<Aggregate(nameof decide, nameof fold, nameof start)>]
    let guarded (before: Document) (_: Request) (action: Decision) (after: Document) =
        match action with
        | PersistEvent (Completed key) ->
            match before.Progress, after.Progress with
            | Some (Waiting current), Some (Finished stored) -> current = key && key = stored
            | _ -> false
        | _ -> true

    let timed command state =
        if command.Time > 0 then decide command state else DeferEvent Rejected

    [<Aggregate(nameof timed, nameof fold, nameof start)>]
    let needsTime (_: Document) = true

    let ignore (_: Request) (_: Document) = Ignore

    [<Aggregate(nameof ignore, nameof fold, nameof start)>]
    let unsupported (_: Document) = true

module Counter =
    type State = { Count: int }
    type Command = Increment | Reset
    type Event = Added | Cleared | Refused
    let initial () = { Count = 0 }
    let decide command state =
        match command with
        | Increment when state.Count < 2 -> PersistEvent Added
        | Increment -> DeferEvent Refused
        | Reset -> PersistEvent Cleared

    let fold event state =
        match event with
        | Added -> { Count = state.Count + 1 }
        | Cleared -> initial ()
        | Refused -> state

    let nonnegative state = state.Count >= 0

    [<Aggregate(nameof decide, nameof fold, nameof initial); Invariant(nameof nonnegative)>]
    let bounded state = state.Count <= 2

    [<Aggregate(nameof decide, nameof fold, nameof initial)>]
    let tooSmall state = state.Count < 2

    let unsafeFold event state =
        if state.Count = 1 && event = Added then failwith "cannot apply"
        fold event state

    [<Aggregate(nameof decide, nameof unsafeFold, nameof initial)>]
    let safe (_: State) = true

module EventPurity =
    type MutableEvent = { mutable Owner: int }
    let initialState () = initial ()

    let request (Reserve id) (_: State) =
        PersistEvent { Owner = id }

    let rewrite (event: MutableEvent) (before: State) =
        event.Owner <- 0
        before

    // This would pass if the rule saw only the rewritten event.
    [<Aggregate(nameof request, nameof rewrite, nameof initialState)>]
    let originalPayload (_: State) (_: Command) (action: Action<MutableEvent>) (_: State) =
        match action with
        | PersistEvent event -> event.Owner = 0
        | _ -> false

module PersistOnly =
    type Write<'event> = PersistEvent of 'event

    let initialState () = initial ()
    let request (Reserve id) (_: State) = PersistEvent (Reserved id)
    let evolve event state = fold event state

    [<Aggregate(nameof request, nameof evolve, nameof initialState)>]
    let recordsOwner (_: State) (Reserve id) (PersistEvent event: Write<Event>) (after: State) =
        match event, after.Owner with
        | Reserved owner, Some stored -> id = owner && id = stored
        | _ -> false

    type Other = Publish of Event
    let publish (Reserve id) (_: State) = Publish (Reserved id)

    [<Aggregate(nameof publish, nameof evolve, nameof initialState)>]
    let unsupportedSingle (_: State) = true
