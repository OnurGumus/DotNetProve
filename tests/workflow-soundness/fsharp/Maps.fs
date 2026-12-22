module Maps

open System

type Catalog = { Titles: Map<string,string> }

let both catalog = catalog.Titles.ContainsKey "A" && catalog.Titles.ContainsKey "B"

[<Prove>]
let count catalog = not (both catalog) || catalog.Titles.Count >= 2

[<Prove>]
let replacement catalog value =
    let next = { Titles = catalog.Titles.Add("B", value) }
    not (next.Titles.ContainsKey "A") || next.Titles.Count >= 2 || catalog.Titles.Count = Int32.MaxValue

type State = Waiting | Hit
type Command = Inspect of Catalog | Ignore

let step state = function
    | Inspect catalog when both catalog && catalog.Titles.Count = 1 -> Hit
    | _ -> state

[<Reachable(nameof step, nameof Waiting)>]
let impossible state = state = Hit

let validStep state = function
    | Inspect catalog when both catalog && catalog.Titles.Count = 2 -> Hit
    | _ -> state

[<Reachable(nameof validStep, nameof Waiting)>]
let possible state = state = Hit

[<Prove>]
let validDate (dates: Map<int,DateTime>) =
    not (dates.ContainsKey 0) || dates[0] >= DateTime.MinValue && dates[0] <= DateTime.MaxValue

[<Prove>]
let signedDuration (spans: Map<int,TimeSpan>) =
    not (spans.ContainsKey 0) || spans[0] >= TimeSpan.Zero

// During replay a fresh map must obey the same constraints as the map
// from the inductive step. The only shortest path uses two Ignore commands.
type Progress = Empty | Ready | Done
let staged phase = function
    | Inspect catalog when both catalog && catalog.Titles.Count = 1 -> Done
    | Ignore when phase = Empty -> Ready
    | Ignore when phase = Ready -> Done
    | _ -> phase

[<Reachable(nameof staged, nameof Empty)>]
let stagedGoal phase = phase = Done

module Requests =
    type Action = Cue of string * DateTimeOffset * string | Pause

    [<OpaqueDeterministic; System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    let label (title: string) = title.ToUpperInvariant()

    let select state = function
        | Cue (code, time, title) when code = "FM" && time = DateTimeOffset.MinValue &&
                                      not (isNull title) && label title = label title -> Hit
        | _ -> state

    [<Reachable(nameof select, nameof Waiting)>]
    let selected state = state = Hit

module CommandReuse =
    type Message = Choice<int,unit>
    let initial () : Message = Choice2Of2 ()
    let remember (state: Message) (cmd: Message) =
        match cmd with
        | Choice1Of2 7 when obj.ReferenceEquals(state, cmd) -> Choice1Of2 8
        | Choice1Of2 7 -> cmd
        | _ -> state

    let repeat state cmd =
        if Requests.label "fm" = Requests.label "fm" then remember state cmd else state

    // Run the very same transition with its implementation and with --opaque.
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    let label (code: string) = code
    let checkedRepeat state cmd =
        if label "fm" = label "fm" then remember state cmd else state

    [<Reachable(nameof checkedRepeat, nameof initial)>]
    let concreteReuse (state: Message) = state = Choice1Of2 8

    [<Reachable(nameof repeat, nameof initial)>]
    let opaqueReuse (state: Message) = state = Choice1Of2 8

    let distinct (state: Message) (cmd: Message) =
        match state, cmd with
        | Choice1Of2 7, Choice1Of2 7 when not (obj.ReferenceEquals(state, cmd)) &&
                                           Requests.label "fm" = Requests.label "fm" -> Choice1Of2 8
        | _, Choice1Of2 7 -> cmd
        | _ -> state

    [<Reachable(nameof distinct, nameof initial)>]
    let opaqueDistinct (state: Message) = state = Choice1Of2 8

// Each further command more than doubles the solver work, and none can make
// the goal hold for every helper. The search must give up early.
module CueSearch =
    type State = { Track: int; Code: string }
    type Command = Cue of string * int | Stop
    let initial () = { Track = 0; Code = "" }
    let step state = function
        | Cue (code, _) when Requests.label code = code -> { Track = 1; Code = code }
        | Cue (code, _) -> { Track = 2; Code = code }
        | Stop -> state

    [<Reachable(nameof step, nameof initial)>]
    let dependentCue state = state.Track = 1

// A faulty cue replaces the only track while locked. Replaying three
// commands must preserve distinct scalar values across merged list stores.
module Playlist =
    type State = { Tracks: int64 list; Locked: bool }
    type Action = Cue of int64 | Play | Lock
    let initial () = { Tracks = []; Locked = false }
    let step state command =
        match command with
        | Cue n when not state.Locked && state.Tracks.Length < 2 ->
            { state with Tracks = state.Tracks @ [n] }
        | Cue n when state.Locked && state.Tracks.Length = 1 -> { state with Tracks = [n] }
        | Lock -> { state with Locked = true }
        | Play ->
            match state.Tracks with
            | [] -> state
            | _ :: tail -> { state with Tracks = tail }
        | _ -> state

    let capacity state = state.Tracks.Length <= 2

    [<StateMachine(nameof step, nameof initial); Invariant(nameof capacity)>]
    let lockedTracks before command after =
        match command with
        | Cue _ when before.Locked ->
            let n = before.Tracks.Length
            after.Tracks.Length = n &&
            (n = 0 || after.Tracks[0] = before.Tracks[0]) &&
            (n < 2 || after.Tracks[1] = before.Tracks[1])
        | _ -> true

module Filters =
    type Track = { Enabled: bool }
    type Batch = { Songs: Track list }
    type Player = Silent | Playing
    type Action = Load of Batch | Pause
    let enabled tracks = List.filter (fun track -> track.Enabled) tracks
    let tune state = function
        | Load batch when (enabled batch.Songs).Length <> (enabled batch.Songs).Length -> Playing
        | _ -> state

    [<Reachable(nameof tune, nameof Silent)>]
    let inconsistentFilter state = state = Playing

    let keep state = function
        | Load batch when (List.filter (fun _ -> true) batch.Songs).Length <> batch.Songs.Length -> Playing
        | _ -> state

    [<Reachable(nameof keep, nameof Silent)>]
    let uniformFilter state = state = Playing
