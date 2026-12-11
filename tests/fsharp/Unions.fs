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

// Its cases are public: code not proved may make `Positive -5`, so the
// invariant isn't taken on trust (nor checked).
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
