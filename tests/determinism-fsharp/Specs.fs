module Stable

let mutable offset = 0
let setOffset (n: int) = offset <- n

[<Deterministic>]
let addOffset (n: int) = n + offset

[<Deterministic>]
let cancels (n: int) = n + offset - offset

[<Deterministic>]
let fixedOffset (n: int) =
    Prove.Assume((offset = 1))
    n + offset

[<Deterministic>]
let isEven (n: int) = n % 2 = 0

open System
open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

type Limits = { Last: int option }
type Request = { Version: int }

[<Pure; Deterministic>]
let isOld (limits: Limits) (request: Request) : bool =
    Contract.Ensures(limits.Last.IsSome || not (Contract.Result<bool>()))
    match limits.Last with
    | None -> false
    | Some last -> request.Version <= last

[<Prove>]
let nothingIsOldAtFirst (request: Request) =
    not (isOld { Last = None } request)

[<Deterministic>]
let fromRequest (request: Request) = { Last = Some request.Version }

[<Deterministic>]
let label (value: string option) =
    match value with
    | Some text -> text
    | None -> "unknown"

[<Deterministic>]
let wrap (text: string) = Some text

type Decision = Old | New

[<Deterministic>]
let decide (now: DateTimeOffset) (expires: DateTimeOffset) =
    if now > expires then Old else New

[<Deterministic>]
let remember (versions: Map<string, int>) (key: string) (value: int) =
    versions.Add(key, value)

[<Deterministic; ProveFails "different results for the same arguments">]
let unstableRecord () = { Last = Some offset }

[<Deterministic; ProveFails "different results for the same arguments">]
let unstableOption () = if offset = 0 then Some 0 else None

[<Deterministic; ProveFails "different results for the same arguments">]
let unstableString () = if offset = 0 then "A" else "B"

[<Deterministic; ProveFails "different results for the same arguments">]
let unstableDecision () = if offset = 0 then Old else New

[<Deterministic; ProveFails "different results for the same arguments">]
let unstableMap (versions: Map<int, int>) = versions.Add(0, offset)

[<Deterministic; ProveFails "skipped: [Deterministic] cannot compare reference identity">]
let sameObject (a: Request) (b: Request) = obj.ReferenceEquals(a, b)

type Mutable = { mutable Value: int }
type Wrapper = { Inner: Mutable }

[<Deterministic; ProveFails "skipped: [Deterministic] unsupported or mutable type">]
let readMutable (wrapper: Wrapper) = wrapper.Inner.Value

[<Pure; Deterministic; MethodImpl(MethodImplOptions.NoInlining)>]
let read (item: Mutable) =
    Contract.Ensures(Contract.Result<int>() = item.Value)
    item.Value

[<Prove>]
let useRead (n: int) = read { Value = n } = n

type Envelope = { Request: Request; Name: string; Expires: DateTimeOffset option }

[<Deterministic>]
let envelope (version: int) (name: string) (expiry: DateTimeOffset option) =
    { Request = { Version = version }; Name = name; Expires = expiry }

[<Deterministic>]
let freshOrOriginal (value: Request) =
    if offset = 0 then value else { Version = value.Version }

[<Deterministic>]
let requestOption (request: Request option) = request

[<Deterministic>]
let sameMap (m: Map<int, string>) =
    if offset = 0 then m.Add(1, "a").Add(2, "b") else m.Add(2, "b").Add(1, "a")

[<Deterministic; ProveFails "skipped: [Deterministic] cannot compare reference identity">]
let interned (s: string) = obj.ReferenceEquals(s, "known")

[<Deterministic; ProveFails "skipped: [Deterministic] cannot compare reference identity">]
let sameSome (a: int option) (b: int option) = obj.ReferenceEquals(a, b)

[<Deterministic; ProveFails "different results for the same arguments">]
let changedKey () = Map.empty.Add(offset, 42)

[<Deterministic; ProveFails "different results for the same arguments">]
let nullPayload () : string option = if offset = 0 then Some null else None

[<Deterministic>]
let atInstant (now: DateTimeOffset) = now

type Flag = { Flag: bool }
type Sign = Positive
type Signed = { Sign: Sign }
type Nested = { Child: Flag; Direction: Sign option }

[<Deterministic>]
let canonicalFlag (x: Flag) =
    if offset = 0 then x.Flag else (if x.Flag then true else false)

[<Deterministic>]
let nestedFlag (x: Nested) = if offset = 0 then x.Child.Flag else (if x.Child.Flag then true else false)

[<Deterministic>]
let onlySign (x: Signed) = if offset = 0 then x.Sign else Positive

[<Deterministic>]
let nestedSign (x: Nested) =
    if offset = 0 then x.Direction
    elif x.Direction.IsSome then Some Positive
    else None

[<Deterministic>]
let sameDate (m: Map<int, DateTime>) =
    if offset = 0 || not (m.ContainsKey 0) then m else m.Add(0, m.[0])

[<Deterministic>]
let sameInstant (m: Map<int, DateTimeOffset>) =
    if offset = 0 || not (m.ContainsKey 0) then m else m.Add(0, m.[0])

[<Deterministic; ProveFails "different results for the same arguments">]
let forwardedRecord (x: Request option) =
    if offset = 0 then x else Some { Version = 1 }

[<Deterministic; ProveFails "different results for the same arguments">]
let forwardedField (x: Envelope) =
    if offset = 0 then x.Request else { Version = 1 }

type Native = { Value: nativeint; Size: unativeint }

[<Deterministic>]
let nativeRecord (x: Native) = { Value = x.Value; Size = x.Size }

[<Deterministic>]
let nativeOption (x: nativeint option) = x

[<Deterministic>]
let nativeMap (m: Map<nativeint, unativeint>) = m

// A valid input can still distinguish the branches.
type RecordedDecision = { Decision: Decision }

[<Deterministic; ProveFails "different results for the same arguments">]
let changedDecision (x: RecordedDecision) = if offset = 0 then x.Decision else Old

[<Deterministic; ProveFails "different results for the same arguments">]
let changedFlag (x: Flag) = if offset = 0 then x.Flag else false

[<Deterministic; ProveFails "different results for the same arguments">]
let changedInstant (m: Map<int, DateTimeOffset>) =
    if offset = 0 || not (m.ContainsKey 0) then m else m.Add(0, DateTimeOffset.MinValue)

[<Deterministic>]
let stablePayload (x: Request option) =
    if offset = 0 then x
    else
        match x with
        | None -> None
        | Some r -> Some { Version = r.Version }

[<Deterministic; ProveFails "different results for the same arguments">]
let forwardedNested (x: Request option option) =
    if offset = 0 then x else Some (Some { Version = 1 })

[<Deterministic>]
let nestedPayload (x: Flag option option) =
    match x with
    | Some (Some f) when offset <> 0 -> Some (Some { Flag = if f.Flag then true else false })
    | _ -> x

[<Deterministic; ProveFails "different results for the same arguments">]
let changedNested (x: Flag option option) =
    match x with
    | Some (Some f) when offset <> 0 -> Some (Some { Flag = not f.Flag })
    | _ -> x

[<Deterministic; ProveFails "skipped: collection value of type">]
let recordMap (m: Map<int, Request>) = m

[<Deterministic; ProveFails "skipped: collection value of type">]
let optionMap (m: Map<int, int option>) = m

type Deadlines = { Last: DateTimeOffset option }

[<Pure; Deterministic; ProveFails "different results for the same arguments">]
let isPast (limits: Deadlines) =
    match limits.Last with
    | None -> false
    | Some last -> DateTimeOffset.UtcNow > last

[<Pure; Deterministic>]
let ticks () = DateTime.UtcNow.Ticks

[<Pure; Deterministic; ProveFails "Random.Shared.Next has an invalid range|advances Random.Shared state|different results for the same arguments">]
let roll (sides: int) = Random.Shared.Next sides

[<Pure; Deterministic; ProveFails "different results for the same arguments">]
let tick () = Environment.TickCount

[<Pure; Deterministic>]
let fresh () = Guid.NewGuid() = Guid.Empty

[<Deterministic>]
let ignoresClock (n: int) =
    DateTimeOffset.UtcNow |> ignore
    n

[<Deterministic>]
let savedTick () =
    let t = Environment.TickCount
    t - t

[<Deterministic; ProveFails "different results for the same arguments">]
let twoTicks () = Environment.TickCount - Environment.TickCount

// The postcondition relates the result to the original limits. A caller
// also needs to know that the call preserves the input record.
[<Deterministic>]
let advance (version: int) (limits: Limits) : Limits =
    Contract.Ensures(
        limits.Last.IsNone
        || (Contract.Result<Limits>().Last.IsSome
            && Contract.Result<Limits>().Last.Value >= limits.Last.Value))
    match limits.Last with
    | Some last when version <= last -> limits
    | _ -> { limits with Last = Some version }

let wasSeen (limits: Limits) version =
    match limits.Last with
    | None -> false
    | Some last -> version <= last

[<Prove>]
let advancingKeepsOld (limits: Limits) version next =
    not (wasSeen limits version) || wasSeen (advance next limits) version

[<Deterministic>]
let fromResult (r: Result<int, string>) = match r with Ok n -> n | Error _ -> 0

[<Deterministic>]
let resultOutput (n: int) : Result<int, string> =
    if n > 0 then Ok n else Error "small"

[<Deterministic>]
let resultStrings (r: Result<string, string>) = r

[<Deterministic; ProveFails "different results for the same arguments">]
let changedCase () : Result<int, int> = if offset = 0 then Ok 0 else Error 0

[<Deterministic; ProveFails "different results for the same arguments">]
let changedOk () : Result<int, string> = Ok offset

[<Deterministic; ProveFails "different results for the same arguments">]
let changedError () : Result<int, string> = Error (if offset = 0 then "A" else "B")

[<Deterministic; ProveFails "skipped: [Deterministic] unsupported or mutable type">]
let mutableError (r: Result<int, Mutable>) = r

type Item = { Name: string; At: DateTimeOffset }

[<Deterministic>]
let isOlder (a: Item) (b: Item) = a.At < b.At

[<Prove>]
let ticksAgree (a: Item) (b: Item) = a.At.UtcTicks >= b.At.UtcTicks || a.At < b.At

type Taken = Accepted | Repeat
type Refused = Expired | Different

[<Deterministic>]
let take (n: int) : Result<Taken, Refused> =
    if n > 0 then Ok Accepted
    elif n = 0 then Ok Repeat
    else Error Expired

[<Prove>]
let okEquality (n: int) = (take n = Ok Accepted) = (n > 0)

[<Prove>]
let errorEquality (n: int) = (take n <> Error Expired) = (n >= 0)

[<ProveFails "returns false">]
let wrongUnion (n: int) = n >= 0 || take n = Error Different

[<Deterministic>]
let stableResult (r: Result<Request, string>) =
    match r with
    | Ok item when offset = 0 -> Ok { Version = item.Version }
    | _ -> r

[<Deterministic>]
let resultField (r: Result<Taken, Refused>) = r

type Response = { Outcome: Result<int, string> }

[<Deterministic>]
let response (r: Response) = { Outcome = r.Outcome }

[<Prove>]
let allOutcomes (r: Result<Taken, Refused>) =
    r = Ok Accepted || r = Ok Repeat || r = Error Expired || r = Error Different

[<Deterministic; NoThrow; NoOverflow>]
let rec countMarks (text: string) =
    Contract.Requires(not (isNull text) && text.Length <= 10000)
    Contract.Ensures(0 <= Contract.Result<int>() && Contract.Result<int>() <= text.Length)
    if text.Length = 0 then 0
    else (if text[0] = '#' then 1 else 0) + countMarks (text.Substring 1)

[<Prove; NoThrow; NoOverflow>]
let rec sameMarks (a: string) (b: string) =
    Contract.Requires(not (isNull a) && not (isNull b))
    Prove.Decreases(int64 a.Length)
    Contract.Requires(a.Length = b.Length && a.Length <= 10000)
    Contract.Requires(Contract.ForAll(0, a.Length, fun i -> (a[i] = '#') = (b[i] = '#')))
    Contract.Ensures(countMarks a = countMarks b)
    if a.Length > 0 then sameMarks (a.Remove(0, 1)) (b.Remove(0, 1))

type Order = { Id: string; Count: int }

[<Deterministic>]
let addOne (order: Order) = { order with Count = order.Count + 1 }
