// The F# twin of tests/broken/Records.cs: a public record can't keep an
// invariant (anyone can write { Lo = 1; Hi = 0 }), so its constructor is
// reported. The prover's exit code here is 1.
module Records
open System.Diagnostics.Contracts

type Range =
    { Lo: int; Hi: int }
    [<ContractInvariantMethod>]
    member private r.ObjectInvariant() = Contract.Invariant(r.Lo <= r.Hi)

// A mutable public field: its setter is reported too.
type Gauge =
    { mutable Level: int }
    [<ContractInvariantMethod>]
    member private g.ObjectInvariant() = Contract.Invariant(g.Level >= 0)

// A contracted method returning null of an F# type: F# callers take its
// result as never null, so it is reported.
type Tag = { Id: int }

type Tags =
    static member Find(k: int) : Tag =
        Contract.Requires(k >= 0)
        if k = 0 then Unchecked.defaultof<Tag> else { Id = k }

// A union with public cases can't keep an invariant either: any code may
// write `Positive -5`. Each NewX is reported, and nothing takes the
// invariant on trust (positiveIsPositive fails).
type Signed =
    | Positive of p: int
    | Negative of n: int
    [<ContractInvariantMethod>]
    member private s.ObjectInvariant() =
        Contract.Invariant(
            match s with
            | Positive p -> p > 0
            | Negative n -> n < 0)

[<ProveFails("returns false")>]
let positiveIsPositive (s: Signed) =
    match s with
    | Positive p -> p > 0
    | Negative _ -> true

// A public factory with no contract that makes a case through NewX (a
// call, not newobj): still proved, and reported, as the union's invariant
// is taken on trust everywhere else.
type Reading =
    private
    | Degrees of d: int
    | NoReading
    [<ContractInvariantMethod>]
    member private r.ObjectInvariant() =
        Contract.Invariant(
            match r with
            | Degrees d -> d >= -273
            | NoReading -> true)

    static member Make(d: int) = Degrees d

// The same through a private helper the public factory calls.
module Readings =
    let private degrees d = Reading.Make d
    let makeVia (d: int) = degrees d

// A case made in the constructor of an internal class, which a public
// function calls: nothing checks that constructor at `new`, so the
// function is proved (and fails).
type internal ReadingHolder(d: int) =
    member val Held = Degrees d

[<ProveFails("breaks its invariant")>]
let readingHeld () = ReadingHolder(-500).Held

// A case made in a closure: code outside calls it with anything. F#
// compiles this one into a method taking the closure's argument after
// unit. That argument has one value, while d can violate the invariant.
let readingMaker () : int -> Reading = Degrees

// The same capturing `by`: F# compiles it into a method taking `by` and
// then the closure's argument, proved as any method, and reported.
let readingShifted (by: int) : int -> Reading = fun d -> Degrees (d + by)

// Closures F# can't compile into methods (kept in a list): classes with an
// Invoke. Both are reported skipped: one that captures nothing as its
// FSharpFunc `this` isn't read yet, one that captures `by` as alone `by`
// would be anything.
let readingClosures () : (int -> Reading) list = [ fun d -> Degrees d ]
let readingClosuresBy (by: int) : (int -> Reading) list = [ fun d -> Degrees (d + by) ]

// The file initializer makes an invalid case. Its invariant must fail
// at creation and a caller cannot take the bad value on trust.
type Thermo =
    private
    | Temp of d: int
    | Off
    static let bad = Temp -500
    static member Bad = bad
    [<ContractInvariantMethod>]
    member private t.ObjectInvariant() =
        Contract.Invariant(
            match t with
            | Temp d -> d >= -273
            | Off -> true)

// A struct union: no `new` checks it (default(Count) is a case too), so
// its invariant is never taken on trust (countOk fails).
[<Struct>]
type Count =
    private
    | Count of n: int
    [<ContractInvariantMethod>]
    member private c.ObjectInvariant() =
        Contract.Invariant(
            match c with
            | Count n -> n >= 0)

    static member Of(n: int) = Count n

[<ProveFails("returns false")>]
let countOk (c: Count) =
    match c with
    | Count n -> n >= 0

// NewX itself as a function value: whoever calls it passes anything.
let readingOf : int -> Reading = Degrees

// Public cases, and a field-less case that breaks the invariant: the
// union's static constructor isn't modelled, so what reaches it (NewScored
// here) is skipped.
type Mark =
    | Scored of s: int
    | Blank
    [<ContractInvariantMethod>]
    member private m.ObjectInvariant() =
        Contract.Invariant(
            match m with
            | Scored _ -> true
            | Blank -> false)

// Its field-less case breaks the invariant: the object the static
// constructor makes for it does, so its static constructor fails and
// nothing may take the invariant on trust.
type Odd =
    private
    | Fine of n: int
    | Broken
    [<ContractInvariantMethod>]
    member private o.ObjectInvariant() =
        Contract.Invariant(
            match o with
            | Fine n -> n > 0
            | Broken -> false)

[<ProveFails("skipped: the static constructor of Records/Odd")>]
let neverBroken (o: Odd) =
    match o with
    | Broken -> false
    | Fine _ -> true

// With four cases or more, F# makes a case without fields with the union's
// own constructor (new Odd4(tag)): its invariant is checked there too.
type Odd4 =
    private
    | Fine of n: int
    | A of a: int
    | B of b: int
    | Broken
    [<ContractInvariantMethod>]
    member private o.ObjectInvariant() =
        Contract.Invariant(
            match o with
            | Fine n -> n > 0
            | A _ | B _ -> true
            | Broken -> false)

[<ProveFails("skipped: the static constructor of Records/Odd4")>]
let neverBroken4 (o: Odd4) =
    match o with
    | Broken -> false
    | _ -> true

// An invariant that reads a case's own field: checked once the static
// constructor has set them all, so Broken is seen to break it.
type Odd5 =
    private
    | Fine of n: int
    | Broken
    [<ContractInvariantMethod>]
    member private o.ObjectInvariant() =
        Contract.Invariant(not (LanguagePrimitives.PhysicalEquality o Odd5.Broken))

[<ProveFails("skipped: the static constructor of Records/Odd5")>]
let neverBroken5 (o: Odd5) =
    match o with
    | Broken -> false
    | _ -> true

// A copy made with MemberwiseClone isn't one of the objects the static
// constructor made: an input may be another Crimson, so this is skipped.
type Hue =
    | Crimson
    | Teal
    member h.Copy() = h.MemberwiseClone() :?> Hue

[<ProveFails("skipped: comparing an object with one a static constructor made")>]
let crimsonIsTheOne (h: Hue) =
    match h with
    | Crimson -> LanguagePrimitives.PhysicalEquality h Hue.Crimson
    | _ -> true

type CapturedCounter() =
    let mutable n = 0
    [<ContractInvariantMethod>]
    member private _.Inv() = Contract.Invariant(n >= 0)
    member this.Change(k: int) = fun () -> n <- k

// An implicit F# non-null field can still be left at its default.
type MissingCounter() =
    [<DefaultValue>]
    val mutable Counter: CapturedCounter

[<ProveFails("skipped: the static constructor of Records/Thermo")>]
let badTemperature () =
    match Thermo.Bad with
    | Temp d -> d >= -273
    | Off -> true
