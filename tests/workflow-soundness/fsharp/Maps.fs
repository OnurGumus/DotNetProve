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
