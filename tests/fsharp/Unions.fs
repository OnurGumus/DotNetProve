// F#'s unions: each case a class of a closed hierarchy (its constructors
// internal), a case without fields one object kept in a static field.
module Unions

open System.Diagnostics.Contracts

type Shape =
    | Circle of r: int
    | Rect of w: int * h: int
    | Point

[<Prove>]
let squareOfTwo (s: Shape) =
    match s with
    | Rect (2, 2) ->
        (match s with
         | Rect (w, h) -> w * h = 4
         | _ -> false)
    | _ -> true

[<Prove>]
let everyShape (s: Shape) =
    match s with
    | Circle _ | Rect _ | Point -> true

[<ProveFails("returns false")>]
let alwaysRound (s: Shape) =
    match s with
    | Circle _ -> true
    | _ -> false

[<Prove>]
let madeRect (w: int) =
    match Rect (w, 1) with
    | Rect (a, b) -> a = w && b = 1
    | _ -> false

// A case without fields is one object, kept in a static field.
[<Prove>]
let madePoint () =
    match Point with
    | Point -> true
    | _ -> false

// With four cases or more F# switches on the case's Tag.
type Command =
    | Stop
    | Go of speed: int
    | Turn of degrees: int
    | Wait of ms: int
    | Beep

[<Prove>]
let speedOf (c: Command) =
    let v =
        match c with
        | Go s -> s
        | Turn _ | Wait _ -> 1
        | Stop | Beep -> 0
    match c with
    | Go s when s > 5 -> v > 5
    | _ -> true

[<ProveFails("returns false")>]
let neverBeeps (c: Command) =
    match c with
    | Beep -> false
    | _ -> true

// A recursive union: a case holds others.
type Expr =
    | Lit of int
    | Add of Expr * Expr
    | Neg of Expr

[<Prove>]
let addOfLits (e: Expr) =
    match e with
    | Add (Lit a, Lit b) when a = 1 && b = 2 ->
        (match e with
         | Add (Lit x, Lit y) -> x + y = 3
         | _ -> false)
    | _ -> true

[<Prove>]
let builtTree (a: int) =
    match Neg (Add (Lit a, Lit 1)) with
    | Neg (Add (Lit x, Lit 1)) -> x = a
    | _ -> false

// A union with an invariant: each case is checked where it is made, and
// the invariant runs on each case. Its cases are private: only this
// module's code makes one, all of it proved.
type Temp =
    private
    | Celsius of c: int
    | Kelvin of k: int
    | Unknown
    [<ContractInvariantMethod>]
    member private t.ObjectInvariant() =
        Contract.Invariant(
            match t with
            | Celsius c -> c >= -273
            | Kelvin k -> k >= 0
            | Unknown -> true)

    static member FromKelvin(k: int) =
        Contract.Requires(k >= 0)
        Kelvin k

    // Forgets the Requires.
    [<ProveFails("new Kelvin breaks its invariant")>]
    static member FromKelvinUnchecked(k: int) = Kelvin k

    // `this` is one of the cases, holding the invariant.
    [<Prove>]
    member t.AboveAbsoluteZero() =
        match t with
        | Celsius c -> c >= -273
        | Kelvin k -> k >= 0
        | Unknown -> true

[<Prove>]
let kelvinOk (t: Temp) =
    match t with
    | Kelvin k -> k >= 0
    | _ -> true

[<Prove>]
let madeKelvin (k: int) =
    Prove.Assume(k >= 0)
    match Temp.FromKelvin k with
    | Kelvin k2 -> k2 = k
    | _ -> false

// Its field-less case breaks the invariant: the object the static
// constructor makes for it does, so nothing may take the invariant on trust.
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

[<ProveFails("skipped: the static constructor of Unions/Odd")>]
let neverBroken (o: Odd) =
    match o with
    | Broken -> false
    | Fine _ -> true

// Point is one object, made by Shape's static constructor: an input of
// another type (obj here) may be it.
[<ProveFails("skipped: comparing an object with one a static constructor made")>]
let notPoint (o: obj) = not (LanguagePrimitives.PhysicalEquality o (box Point))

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

[<ProveFails("skipped: the static constructor of Unions/Odd4")>]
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

[<ProveFails("skipped: the static constructor of Unions/Odd5")>]
let neverBroken5 (o: Odd5) =
    match o with
    | Broken -> false
    | _ -> true

// Cases without fields only: each one object of the one type.
type Light =
    | Red
    | Green
    | Blue

[<ProveFails("returns false")>]
let neverRed (l: Light) = not (LanguagePrimitives.PhysicalEquality l Red)

[<ProveFails("returns false")>]
let neverRedByCase (l: Light) =
    match l with
    | Red -> false
    | _ -> true

// An internal union: its NewX are public, but only this assembly sees
// them, and every case it makes is checked there. Its invariant holds.
type internal Gauge =
    | Level of l: int
    | Off
    [<ContractInvariantMethod>]
    member private g.ObjectInvariant() =
        Contract.Invariant(
            match g with
            | Level l -> l >= 0
            | Off -> true)

[<Prove>]
let internal levelOk (g: Gauge) =
    match g with
    | Level l -> l >= 0
    | Off -> true

// Four cases, the field-less one made as new Cmd(tag), its invariant
// holding: asked of Z3, as F#'s match on the tag doesn't fold.
type Cmd =
    private
    | Ahead of a: int
    | Left of l: int
    | Right of r: int
    | Halt
    [<ContractInvariantMethod>]
    member private c.ObjectInvariant() =
        Contract.Invariant(
            match c with
            | Ahead a -> a > 0
            | _ -> true)

[<Prove>]
let aheadIsPositive (c: Cmd) =
    match c with
    | Ahead a -> a > 0
    | _ -> true
