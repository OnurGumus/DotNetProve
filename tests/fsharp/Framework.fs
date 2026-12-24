// Framework text, dates and GUIDs in F#, also inside workflow histories.
module Framework
open System

// <, <=, > and >= on strings are ordinal, like compare.
[<Prove>]
let ordered (a: string) (b: string) = (a <= b) = (compare a b <= 0) && (a >= b) = not (a < b) && (compare a b = 0) = (a = b)
[<Prove>]
let transitive (a: string) (b: string) (c: string) = not (a < b && b < c) || a < c
[<ProveFails("returns false")>]
let alwaysOrdered (a: string) (b: string) = a <= b

type Email = private Email of string
let create (s: string) =
    if String.IsNullOrWhiteSpace s then Error "empty"
    elif not (s.Contains "@") then Error "no @"
    else Ok (Email (s.Trim()))
[<Prove>]
let created (s: string) =
    match create s with
    | Ok (Email e) -> e.Length > 0 && e.Length <= s.Length
    | Error _ -> true
[<ProveFails("returns false")>]
let longEmail (s: string) =
    match create s with
    | Ok (Email e) -> e.Length > 1
    | Error _ -> true

[<Prove>]
let expiry (now: DateTime) (issued: DateTime) = not (now - issued > TimeSpan.FromMinutes 15.0) || now > issued
[<ProveFails("makes a date out of range")>]
let nextDay (day: DateTime) = day.AddDays 1.0 > day
[<Prove>]
let quarterHour (issued: DateTime) =
    issued > DateTime.MaxValue.AddDays -1.0 || issued.AddMinutes 15.0 - issued = TimeSpan.FromMinutes 15.0
[<Prove>]
let byDay (a: DateTime) (b: DateTime) =
    (a.Ticks / TimeSpan.TicksPerDay < b.Ticks / TimeSpan.TicksPerDay) = (a.Date < b.Date)

let private minute (t: DateTimeOffset) = t.UtcTicks / TimeSpan.TicksPerMinute
let private truncate (t: DateTimeOffset) = t.UtcTicks - t.UtcTicks % TimeSpan.TicksPerMinute
[<Prove>]
let byMinute (a: DateTimeOffset) (b: DateTimeOffset) = (minute a < minute b) = (truncate a < truncate b)

[<Prove>]
let ids (a: Guid) (b: Guid) = (a = b) = (b = a) && (a = Guid.Empty || a <> Guid.Empty)

// Without NoInlining a Release build copies the helper into the workflow,
// and a workflow proof cannot use its quantifier over the characters.
[<OpaqueDeterministic; System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let blank (s: string) : bool = String.IsNullOrWhiteSpace s

type Ticket = { Title: string; Seen: DateTime; Owner: Guid }
type Change = Code of string | Title of string | Seen of DateTime | Claim of Guid
let opened () = { Title = "x"; Seen = DateTime.MinValue; Owner = Guid.Empty }
let change ticket command =
    match command with
    | Code c when not (isNull c) && c.StartsWith 'x' -> { ticket with Title = c }
    | Title t when not (isNull t) && not (blank t) && t.StartsWith("x", StringComparison.Ordinal) -> { ticket with Title = t }
    | Seen t when t - ticket.Seen > TimeSpan.FromMinutes 5.0 -> { ticket with Seen = t }
    | Claim g when ticket.Owner = Guid.Empty -> { ticket with Owner = g }
    | _ -> ticket
[<StateMachine(nameof change, nameof opened)>]
let titled (ticket: Ticket) = ticket.Title.Length > 0 && ticket.Title.[0] = 'x'
[<StateMachine(nameof change, nameof opened)>]
let seenLater (before: Ticket) (_: Change) (after: Ticket) =
    after.Seen = before.Seen || after.Seen - before.Seen > TimeSpan.FromMinutes 4.0
[<StateMachine(nameof change, nameof opened)>]
let claimedOnce (before: Ticket) (_: Change) (after: Ticket) = before.Owner = Guid.Empty || after.Owner = before.Owner
