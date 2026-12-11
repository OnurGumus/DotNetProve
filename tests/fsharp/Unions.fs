// F#'s unions: each case a class of a closed hierarchy (its constructors
// internal), a case without fields one object kept in a static field.
module Unions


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
