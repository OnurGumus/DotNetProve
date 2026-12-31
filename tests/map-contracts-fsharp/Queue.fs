module QueueRules
open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

type SongId = SongId of string
type Request = { Position: int64; Votes: int }
type ByRecord = { Songs: Map<string, Request> }
type ById = { Positions: Map<SongId, int64> }
type Playlist<'note> = { Note: 'note; Last: int64 option }

[<Prove>]
let recordValue (p: ByRecord) k =
    match Map.tryFind k p.Songs with
    | Some r -> p.Songs[k].Position = r.Position
    | None -> not (p.Songs.ContainsKey k)

[<Prove>]
let unionKey (p: ById) k =
    match Map.tryFind k p.Positions with
    | Some n -> p.Positions[k] = n
    | None -> not (p.Positions.ContainsKey k)

[<Prove>]
let genericRecord (p: Playlist<int>) = { p with Last = Some 1L }.Note = p.Note

[<Prove>]
let lowestKey (m: Map<int64, string>) k =
    Map.isEmpty m || not (m.ContainsKey k) || fst (Map.minKeyValue m) <= k

[<MethodImpl(MethodImplOptions.NoInlining)>]
let lowest (m: Map<int64, string>) : int64 = fst (Map.minKeyValue m)

[<AssumeContract("QueueRules::lowest")>]
let lowestContract (m: Map<int64, string>) : int64 =
    Contract.Requires((not (Map.isEmpty m)))
    Contract.Ensures((m.ContainsKey(Contract.Result<int64>())))
    fst (Map.minKeyValue m)

[<Prove>]
let highestKey (m: Map<int64,string>) k =
    if m.IsEmpty then true else
    let top, v = Map.maxKeyValue m
    m.ContainsKey top && m[top] = v && (not (m.ContainsKey k) || top >= k)

[<Prove>]
let literal () =
    let m = Map.ofList [3, 7; -2, 9; 0, 1]
    fst (Map.minKeyValue m) = -2 && snd (Map.maxKeyValue m) = 7

[<Prove>]
let wrappedSame (s: string) (n: int) =
    let m = Map.add (SongId s) n Map.empty
    m[SongId s] = n

[<Prove>]
let replace (p: ByRecord) k (r: Request) =
    let other = {p with Songs = p.Songs.Add(k,r)}
    other.Songs[k].Votes = r.Votes

[<Prove>]
let copied (p: Playlist<string>) = {p with Last = Some 2L}.Note = p.Note

[<ProveFails("returns false")>]
let changed (p: Playlist<int>) = {p with Note = 2}.Note = p.Note

type Queue<'note> =
    { Note: 'note
      Last: int64 option
      Songs: Map<SongId, Request>
      Positions: Map<int64, SongId> }

[<Prove>]
let combined (p: Queue<string>) =
    if Map.isEmpty p.Positions then true else
    let _, id = Map.minKeyValue p.Positions
    match Map.tryFind id p.Songs with
    | Some song -> p.Songs[id].Position = song.Position
    | None -> not (p.Songs.ContainsKey id)

[<Prove>]
let trustedCaller (m: Map<int64,string>) = m.IsEmpty || m.ContainsKey (lowest m)

[<Prove>]
let updated () =
    let m = Map.ofList [0uy, 1; 255uy, 2; 3uy, 3] |> Map.remove 0uy |> Map.add 255uy 4
    fst (Map.minKeyValue m) = 3uy && snd (Map.maxKeyValue m) = 4

[<ProveFails("reads an extremum of an empty map")>]
let empty () = fst (Map.minKeyValue Map.empty<int,int>) = 0

[<ProveFails("returns false")>]
let wrongBound () =
    let m = Map.ofList [ -128y, 0; 1y, 1 ]
    fst (Map.minKeyValue m) = 1y

[<ProveFails("returns false")>]
let wrongValue () =
    let r = { Position = 1L; Votes = 2 }
    let m = Map.add (SongId "a") r Map.empty
    m[SongId "a"].Votes = 3

type TrackId = TrackId of int

[<ProveFails("returns false")>]
let distinctKeys () =
    let m = Map.add (TrackId 0) 1 Map.empty
    m.ContainsKey (TrackId 1)

type Editable = { mutable Votes: int }

[<ProveFails("skipped: collection value of type")>]
let mutableValue (m: Map<int, Editable>) = m.IsEmpty

[<CustomComparison; CustomEquality>]
type ByMagnitude =
    | Magnitude of int
    override _.Equals _ = true
    override _.GetHashCode() = 0
    interface System.IComparable with
        member _.CompareTo _ = 0

[<ProveFails("skipped: collection key of type")>]
let customKey (m: Map<ByMagnitude,int>) = m.IsEmpty

[<Prove>]
let updateQueue (p: Queue<int>) (id: SongId) (n: int64) =
    let r = { Position = n; Votes = 5 }
    let q =
        { p with
            Songs = Map.add id r p.Songs
            Positions = Map.add n id p.Positions }
    q.Note = p.Note && q.Songs[q.Positions[n]].Position = n

[<Prove>]
let sameMinimum (m: Map<int, Request>) =
    if m.IsEmpty then true else
    let i, x = Map.minKeyValue m
    let j, y = Map.minKeyValue m
    i = j && x.Votes = y.Votes

[<Prove>]
let twoTypes (a: Playlist<int>) (b: Playlist<string>) =
    let p = { a with Last = b.Last }
    let q = { b with Last = a.Last }
    q.Note = b.Note && p.Note = a.Note

type Tag<'t when 't :> Tag<'t>> = interface end
type SongTag = inherit Tag<SongTag>
type Id<'t when 't :> Tag<'t>> = Id of string

type ByTypedId = { Positions: Map<Id<SongTag>, int64> }
type SongRequest = { Position: int64; Song: SongId }
type ByName = { Requests: Map<string, SongRequest> }
type Noted<'note> = { At: int64; Note: 'note }
type WithNotes = { Notes: Map<string, Noted<int>> }

[<Prove>]
let genericIdKey (p: ByTypedId) k =
    match Map.tryFind k p.Positions with
    | Some n -> p.Positions[k] = n
    | None -> not (p.Positions.ContainsKey k)

[<Prove>]
let genericIdValue (k: Id<SongTag>) (m: Map<int, Id<SongTag>>) =
    let updated = m.Add(1, k)
    let (Id name) = updated[1]
    let (Id original) = k
    name = original

[<Prove>]
let genericIdCopy (name: string) =
    let m = Map.add ((Id name : Id<SongTag>)) 1 Map.empty
    m[(Id name : Id<SongTag>)] = 1

[<Prove>]
let recordHoldingId (p: ByName) k =
    match Map.tryFind k p.Requests with
    | Some r -> p.Requests[k].Position = r.Position
    | None -> true

[<Prove>]
let genericRecordValue (p: WithNotes) k =
    match Map.tryFind k p.Notes with
    | Some r -> p.Notes[k].Note = r.Note
    | None -> true

[<ProveFails("returns false")>]
let wrongNote () =
    let m = Map.add "song" { At = 2L; Note = 1 } Map.empty
    m["song"].Note = 0

type MutableNote<'t> = { mutable Note: 't }

[<ProveFails("skipped: collection value of type")>]
let mutableNote (m: Map<string, MutableNote<int>>) = m.IsEmpty
