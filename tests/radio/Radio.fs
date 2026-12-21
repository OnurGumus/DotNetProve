module Radio

open System

type Song = { Code: string; Title: string; Airtime: DateTimeOffset }
type Catalog = { LastAired: DateTimeOffset option; Titles: Map<string,string> }
type Selection = FreshPick | Repeat | TitleMismatch | TooLate

let missedSlot last (song: Song) =
    match last with
    | Some t -> song.Airtime <= t
    | None -> false

[<Prove>]
let airtimeBoundary (last: DateTimeOffset option) song =
    match last with
    | None -> not (missedSlot last song)
    | Some t -> missedSlot last song = (song.Airtime < t || song.Airtime = t)

[<Prove>]
let calendar (t: DateTime) (u: DateTime) (a: TimeSpan) (b: TimeSpan) =
    (t <= u && u <= t) = (t = u) && (a < b || a = b || a > b)

type Clock = { LastAired: DateTimeOffset option }
type Tick = Broadcast of DateTimeOffset | Ignore
let start () = { LastAired = None }
let tick clock command =
    match command with
    | Broadcast t -> { LastAired = Some t }
    | Ignore -> clock

[<StateMachine(nameof tick, nameof start)>]
let broadcastTime before command after =
    match command with
    | Broadcast t -> after.LastAired = Some t
    | Ignore -> before.LastAired = after.LastAired

[<Prove>]
let titleLookup (titles: Map<string,string>) key value =
    let added = titles.Add(key, value)
    Map.containsKey key added && Map.tryFind key added = Some value && added[key] = value

let (|MissedSlot|_|) last song = missedSlot last song
let (|OnFile|_|) (catalog: Catalog) song = Map.tryFind song.Code catalog.Titles

let classify (catalog: Catalog) song =
    match song with
    | MissedSlot catalog.LastAired -> TooLate
    | OnFile catalog prior -> if prior = song.Title then Repeat else TitleMismatch
    | _ -> FreshPick

[<Prove>]
let selection (catalog: Catalog) song =
    let late = missedSlot catalog.LastAired song
    match classify catalog song with
    | TooLate -> late
    | FreshPick -> not late && not (catalog.Titles.ContainsKey song.Code)
    | Repeat -> not late && catalog.Titles[song.Code] = song.Title
    | TitleMismatch -> not late && catalog.Titles[song.Code] <> song.Title

[<OpaqueDeterministic>]
[<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let titleFingerprint (title: string) =
    System.Text.Encoding.UTF8.GetBytes(if isNull title then "" else title)
    |> System.Security.Cryptography.SHA256.HashData
    |> Convert.ToHexString

[<Prove>]
let sameTitle a b = a <> b || titleFingerprint a = titleFingerprint b

[<Prove; ProveFails>]
let uniqueFingerprints a b = a = b || titleFingerprint a <> titleFingerprint b

type Edit = Register of string * string | ClearCatalog
let emptyCatalog () : Catalog = { LastAired = None; Titles = Map.empty }
let editCatalog (state: Catalog) command =
    match command with
    | Register (code, value) -> { state with Titles = state.Titles.Add(code, value) }
    | ClearCatalog -> emptyCatalog ()

[<StateMachine(nameof editCatalog, nameof emptyCatalog)>]
let registered (before: Catalog) command (after: Catalog) =
    match command with
    | Register (code, value) -> Map.tryFind code after.Titles = Some value && before.LastAired = after.LastAired
    | ClearCatalog -> after.Titles.IsEmpty

type Playlist = { Tracks: int64 list; Locked: bool }
type Command = Cue of int64 | Play | Lock
let initial () = { Tracks = []; Locked = false }
let step state command =
    match command with
    | Cue n when not state.Locked && state.Tracks.Length < 2 ->
        { state with Tracks = state.Tracks @ [n] }
    | Lock -> { state with Locked = true }
    | Play ->
        match state.Tracks with
        | [] -> state
        | _ :: tail -> { state with Tracks = tail }
    | _ -> state

let capacity state = state.Tracks.Length <= 2

[<StateMachine(nameof step, nameof initial); Invariant(nameof capacity)>]
let playsOne before command after =
    match command, before.Tracks with
    | Play, _ :: rest -> after.Tracks.Length = rest.Length
    | _ -> true

// The capacity invariant makes these the only possible positions.
let sameTracks before after =
    let n = before.Tracks.Length
    after.Tracks.Length = n &&
    (n = 0 || after.Tracks[0] = before.Tracks[0]) &&
    (n < 2 || after.Tracks[1] = before.Tracks[1])

[<StateMachine(nameof step, nameof initial); Invariant(nameof capacity)>]
let lockBlocksCue before command after =
    match command with
    | Cue _ when before.Locked -> sameTracks before after
    | _ -> true

[<StateMachine(nameof step, nameof initial); ProveFails("transition rule fails")>]
let neverLocks (before: Playlist) (_: Command) (after: Playlist) =
    before.Locked || not after.Locked || before.Tracks.IsEmpty

type UnsupportedStation = { LastAired: Uri option }
let hasAired (catalog: UnsupportedStation) = catalog.LastAired.IsSome
[<Prove; ProveFails("skipped: UnsupportedStation.LastAired")>]
let unsupportedField catalog = hasAired catalog

[<Reachable(nameof step, nameof initial); Invariant(nameof capacity)>]
let lockedPlaylist state = state.Locked && not state.Tracks.IsEmpty

[<Reachable(nameof step, nameof initial); Invariant(nameof capacity)>]
let emptyAtStart state = not state.Locked && state.Tracks.IsEmpty

[<Reachable(nameof step, nameof initial); Invariant(nameof capacity)>]
let overCapacity state = state.Tracks.Length > 2

// Projection to a queue model that observes count and lock.
type Model = { Count: int; IsLocked: bool }
let project state = { Count = List.length state.Tracks; IsLocked = state.Locked }
let modelStep model command =
    match command with
    | Cue _ when not model.IsLocked && model.Count < 2 -> { model with Count = model.Count + 1 }
    | Play when model.Count > 0 -> { model with Count = model.Count - 1 }
    | Lock -> { model with IsLocked = true }
    | _ -> model

let agrees left right = left.Count = right.Count && left.IsLocked = right.IsLocked

let emptyModel () = { Count = 0; IsLocked = false }

[<StateMachine(nameof modelStep, nameof emptyModel)>]
let boundedModel state = 0 <= state.Count && state.Count <= 2

[<Prove>]
let correspondingSeeds () = agrees (project (initial ())) (emptyModel ())

[<StateMachine(nameof step, nameof initial); Invariant(nameof capacity)>]
let corresponds before command after =
    agrees (project after) (modelStep (project before) command)

[<StateMachine(nameof step, nameof initial); ProveFails("transition rule fails")>]
let wrongModel before command after =
    let model = project before
    let predicted =
        match command with
        | Cue _ when model.Count < 2 -> { model with Count = model.Count + 1 }
        | _ -> modelStep model command
    agrees (project after) predicted

[<Prove>]
let instants (a: DateTimeOffset) (b: DateTimeOffset) =
    a.UtcTicks >= 0L && a.UtcTicks <= 3155378975999999999L &&
    (a = b) = (a.UtcTicks = b.UtcTicks) && (compare a b < 0) = (a < b)

type Schedule = { Local: DateTime option; Wait: TimeSpan option }
type ScheduleCommand = Schedule of DateTime * TimeSpan | Reset
let unscheduled () = { Local = None; Wait = None }
let schedule (_: Schedule) command =
    match command with
    | Schedule (local, wait) -> { Local = Some local; Wait = Some wait }
    | Reset -> unscheduled ()

[<StateMachine(nameof schedule, nameof unscheduled)>]
let remembersSchedule (_: Schedule) command (after: Schedule) =
    match command with
    | Schedule (local, wait) -> after.Local = Some local && after.Wait = Some wait
    | Reset -> after.Local.IsNone && after.Wait.IsNone

[<Prove>]
let mapCopy (catalog: Catalog) key value other =
    let updated = { catalog with Titles = catalog.Titles.Add(key, value) }
    if key = other then updated.Titles[other] = value
    else Map.tryFind other updated.Titles = Map.tryFind other catalog.Titles

[<Prove>]
let repeatPlay (catalog: Catalog) song =
    let fingerprinted = { song with Title = titleFingerprint song.Title }
    let updated = { catalog with Titles = catalog.Titles.Add(song.Code, titleFingerprint song.Title) }
    match classify updated fingerprinted with
    | Repeat -> not (missedSlot catalog.LastAired song)
    | TooLate -> missedSlot catalog.LastAired song
    | _ -> false

let (|HasTitle|_|) (song: Song) = not (isNull song.Title)
let (|ListedAs|_|) titles song = Map.tryFind song.Code titles

[<Prove>]
let patterns (titles: Map<string,string>) song =
    match song with
    | HasTitle & ListedAs titles old -> not (isNull song.Title) && titles[song.Code] = old
    | _ -> isNull song.Title || not (titles.ContainsKey song.Code)

[<StateMachine(nameof step, nameof initial); Invariant(nameof capacity)>]
let fifo before command after =
    match command with
    | Cue _ when before.Locked || before.Tracks.Length = 2 -> sameTracks before after
    | Cue n when before.Tracks.IsEmpty ->
        after.Tracks.Length = 1 && after.Tracks[0] = n
    | Cue n ->
        after.Tracks.Length = 2 && after.Tracks[0] = before.Tracks[0] && after.Tracks[1] = n
    | Play when before.Tracks.Length = 2 ->
        after.Tracks.Length = 1 && after.Tracks[0] = before.Tracks[1]
    | Play -> after.Tracks.IsEmpty
    | Lock -> sameTracks before after

[<StateMachine(nameof step, nameof initial); ProveFails("transition rule fails")>]
let nonpositiveCodes (_: Playlist) command (_: Playlist) =
    match command with
    | Cue n -> n <= 0L
    | _ -> true

[<Prove>]
let timeBounds (clock: Clock) (span: TimeSpan) (date: DateTime) =
    clock.LastAired <= Some DateTimeOffset.MaxValue &&
    date >= DateTime.MinValue && date <= DateTime.MaxValue &&
    (span < TimeSpan.Zero) = (span.Ticks < 0L)

[<Prove; ProveFails("returns false")>]
let equalTimeAllowed song = not (missedSlot (Some song.Airtime) song)

[<Prove; ProveFails("returns false")>]
let retainsOldTitle (catalog: Catalog) code value =
    let copy = { catalog with Titles = catalog.Titles.Add(code, value) }
    Map.tryFind code copy.Titles = Map.tryFind code catalog.Titles

// More cases force the compiler to use a stored discriminator.
module Tagged =
    type Action = Cue of int64 option | Play | Lock | Shuffle | Replay | Unlock
    let initialState () = initial ()
    let apply state command =
        match command with
        | Lock -> { state with Locked = true }
        | Unlock -> { state with Locked = false }
        | _ -> state
    [<StateMachine(nameof apply, nameof initialState); ProveFails("transition rule fails")>]
    let cannotLock (before: Playlist) (_: Action) (after: Playlist) =
        before.Locked || not after.Locked

    [<StateMachine(nameof apply, nameof initialState, nameof Action.Lock)>]
    let lockRequired (state: Playlist) seen = not state.Locked || seen

module Station =
    type State = { Catalog: Catalog; Tracks: Song list }
    type Event = Cue of Song | Play
    let start () = { Catalog = emptyCatalog (); Tracks = [] }
    let advance state command =
        match command, state.Tracks with
        | Cue song, tracks when tracks.Length < 2 && classify state.Catalog song = FreshPick ->
            let titles = state.Catalog.Titles.Add(song.Code, song.Title)
            { Catalog = { state.Catalog with Titles = titles }; Tracks = tracks @ [song] }
        | Play, head :: tail ->
            { Catalog = { state.Catalog with LastAired = Some head.Airtime }; Tracks = tail }
        | _ -> state

    let bounded state = state.Tracks.Length <= 2

    [<StateMachine(nameof advance, nameof start); Invariant(nameof bounded)>]
    let updatesCatalog before command after =
        match command, before.Tracks with
        | Play, head :: tail -> after.Catalog.LastAired = Some head.Airtime && after.Tracks.Length = tail.Length
        | Cue song, tracks when after.Tracks.Length > tracks.Length ->
            Map.tryFind song.Code after.Catalog.Titles = Some song.Title
        | _ -> after.Tracks.Length = before.Tracks.Length

    [<StateMachine(nameof advance, nameof start); ProveFails("transition rule fails")>]
    let neverPlays (_: State) (_: Event) after =
        after.Catalog.LastAired.IsNone

[<Prove>]
let validAirtime (times: DateTimeOffset list) =
    match times with
    | [] -> true
    | head :: _ -> head >= DateTimeOffset.MinValue && head <= DateTimeOffset.MaxValue

module Deck =
    type State = { Catalog: Catalog; Current: Song option; Next: Song option }
    type Action = Queue of string * DateTimeOffset * string | Play
    let start () = { Catalog = emptyCatalog (); Current = None; Next = None }

    let advance state command =
        match command with
        | Queue (code, time, title) when state.Next.IsNone ->
            let song = { Code = code; Title = title; Airtime = time }
            if classify state.Catalog song <> FreshPick then state
            else
                let titles = state.Catalog.Titles.Add(code, title)
                { state with Catalog = { state.Catalog with Titles = titles }; Next = Some song }
        | Play -> { state with Current = state.Next; Next = None }
        | _ -> state

    let staysOnDeck before command after =
        match command with
        | Play -> obj.ReferenceEquals(before.Next, after.Current)
        | Queue _ -> obj.ReferenceEquals(before.Current, after.Current)

    [<StateMachine(nameof advance, nameof start)>]
    let movesNext before command after = staysOnDeck before command after

    // Same song, but a freshly allocated option breaks the transfer rule.
    let rewrap state command =
        match command, state.Next with
        | Play, Some song -> { state with Current = Some song; Next = None }
        | _ -> advance state command

    [<StateMachine(nameof rewrap, nameof start); ProveFails("transition rule fails")>]
    let losesWrapper before command after = staysOnDeck before command after

    [<Prove>]
    let sharedSong state =
        match state.Current, state.Next with
        | Some a, Some b -> not (obj.ReferenceEquals(state.Current, state.Next)) || obj.ReferenceEquals(a, b)
        | _ -> obj.ReferenceEquals(state.Current, state.Next) = (state.Current.IsNone && state.Next.IsNone)

    [<Prove; ProveFails("returns false")>]
    let neverShared state =
        state.Current.IsNone || not (obj.ReferenceEquals(state.Current, state.Next))

    [<Prove>]
    let freshSlot state (previous: Song option) (song: Song) =
        let fresh = Some song
        not (obj.ReferenceEquals(state.Next, fresh)) && not (obj.ReferenceEquals(previous, fresh))

    [<Prove>]
    let selectTime (catalog: Catalog) (time: DateTimeOffset option) useCatalog =
        let selected = if useCatalog then catalog.LastAired else time
        let copy = { catalog with LastAired = selected }
        (if useCatalog then obj.ReferenceEquals(copy.LastAired, catalog.LastAired)
         else obj.ReferenceEquals(copy.LastAired, time)) &&
        (not (obj.ReferenceEquals(catalog.LastAired, time)) || catalog.LastAired = time)

    [<Prove>]
    let separateTitles (title: string) =
        let a, b = Some title, Some title
        a = b && not (obj.ReferenceEquals(a, b)) && not (obj.ReferenceEquals(a, None))
