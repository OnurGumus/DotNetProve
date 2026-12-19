module Pipelines

open System.Runtime.CompilerServices

// Keep function values visible across optimization boundaries.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let forward (f: int -> int) (g: int -> int) = f >> g

[<MethodImpl(MethodImplOptions.NoInlining)>]
let backward (f: int -> int) (g: int -> int) = f << g

[<MethodImpl(MethodImplOptions.NoInlining)>]
let bindFirst (f: int -> int -> int) a = f a

[<Prove>]
let compositionOrder a x =
    forward ((+) a) ((*) 3) x = 3 * (a + x) &&
    backward ((+) a) ((*) 3) x = a + 3 * x

[<Prove>]
let delayedCall a x =
    let mutable calls = 0
    let sub = bindFirst (fun p q -> calls <- calls + 1; p - q) a
    calls = 0 && sub x = a - x && calls = 1 && sub 0 = a && calls = 2

[<Prove>]
let selectedPartial flag a b =
    let sub = if flag then bindFirst (-) a else bindFirst (-) b
    List.map sub [1; 2] = (if flag then [a - 1; a - 2] else [b - 1; b - 2])

[<ProveFails("returns false")>]
let swappedArguments () = bindFirst (-) 7 3 = -4

[<MethodImpl(MethodImplOptions.NoInlining)>]
let pipeline (alive: int -> bool) (damage: int -> int) units =
    units |> List.filter alive |> List.map damage |> List.fold (+) 0

let positive x = x > 0
let hit armor power = if power > armor then 1 else 0

[<Prove; NoOverflow>]
let totalDamage armor units =
    let n = pipeline positive (hit armor) units
    n >= 0 && n <= units.Length

[<Prove; NoOverflow>]
let composedDamage armor units =
    let damage = forward (bindFirst hit armor) ((*) 1)
    let n = pipeline positive damage units
    n >= 0 && n <= units.Length

[<Prove>]
let damageBoundary () = pipeline positive (hit 2) [0; 2; 3; 3; -1] = 2

[<NoThrow>]
let excludedZero (xs: int list) =
    xs |> List.filter positive |> List.map (fun x -> 6 / x) |> List.fold (+) 0

[<MethodImpl(MethodImplOptions.NoInlining)>]
let divide x = 6 / x

[<NoThrow; ProveFails("divides by zero")>]
let eagerMap () =
    [1; 0] |> List.map divide |> List.filter positive |> List.fold (+) 0

[<MethodImpl(MethodImplOptions.NoInlining)>]
let any (f: int -> bool) xs = List.exists f xs

[<MethodImpl(MethodImplOptions.NoInlining)>]
let all (f: int -> bool) xs = List.forall f xs

[<MethodImpl(MethodImplOptions.NoInlining)>]
let find (f: int -> bool) xs = List.tryFind f xs

[<MethodImpl(MethodImplOptions.NoInlining)>]
let satisfies (f: int -> int) (g: int -> bool) = f >> g

[<Prove>]
let capturedDuality a xs =
    any (fun x -> x >= a) xs = not (all (fun x -> x < a) xs)

[<Prove>]
let composedPredicate a xs =
    let test = satisfies (bindFirst (-) a) positive
    any test xs = not (all (fun x -> a - x <= 0) xs)

[<Prove>]
let pipelineSelection a xs =
    xs |> List.map (bindFirst (-) a) |> List.filter positive |> all positive

[<Prove>]
let firstOrNone a xs =
    match find (fun x -> x >= a) xs with
    | Some v -> v >= a
    | None -> not (any (fun x -> x >= a) xs)

[<Prove>]
let earliest a =
    find (fun x -> x >= a) [1; 3; 4] =
        (if a <= 1 then Some 1 elif a <= 3 then Some 3 elif a <= 4 then Some 4 else None)

[<Prove>]
let matchedHead (xs: int list) =
    if xs.IsEmpty || xs.Head <= 0 then true
    else find positive xs = Some xs.Head

[<Prove>]
let filteredSearch cutoff xs =
    let hits = xs |> List.filter positive |> List.map (hit cutoff)
    match find positive hits with
    | Some n -> n = 1
    | None -> all (fun n -> n = 0) hits

[<Prove>]
let emptySearch () =
    find positive [] = None && all positive [] && not (any positive [])

[<ProveFails("returns false")>]
let wrongMatch () = find positive [0; 2; 3] = Some 3

[<Prove; NoThrow>]
let stopsAtFirst () =
    let test x = 6 / x > 0
    find test [2; 0] = Some 2 && any test [2; 0] && not (all test [-2; 0])

[<NoThrow; ProveFails("divides by zero")>]
let reachesZero () = find (fun x -> 6 / x > 0) [-2; 0]

[<ProveFails("skipped: list callback requires a read-only function")>]
let changingMapper (xs: int list) =
    let mutable count = 0
    let f = forward (fun x -> count <- count + 1; x) ((+) 1)
    let _ = xs |> List.filter positive |> List.map f
    count = 0

[<ProveFails("skipped: list callback requires a read-only function")>]
let changingPredicate (xs: int list) =
    let mutable count = 0
    let f = satisfies (fun x -> count <- count + 1; x) positive
    let _ = any f xs
    count = 0

type UnitStats = { Hp: int; Power: int }

let isAlive unit = unit.Hp > 0
let calculateDamage armor unit = if unit.Power > armor then 1 else 0

let damageFromUnits armor units =
    units
    |> List.filter isAlive
    |> List.map (calculateDamage armor)
    |> List.fold (+) 0

[<Prove; NoOverflow>]
let damageBounds armor units =
    let n = damageFromUnits armor units
    n >= 0 && n <= units.Length

[<Prove>]
let repeatedUnit armor (u: UnitStats) =
    damageFromUnits armor [u; { Hp = 0; Power = 10 }; u] =
        (if u.Hp > 0 && u.Power > armor then 2 else 0)

[<ProveFails("skipped: record list map with a safety obligation"); NoThrow>]
let uncheckedRecordDivision (units: UnitStats list) =
    units |> List.map (fun u -> 6 / u.Power) |> List.fold (+) 0

[<MethodImpl(MethodImplOptions.NoInlining)>]
let anyUnit (f: UnitStats -> bool) xs = List.exists f xs

[<Prove>]
let unitSearch a (xs: UnitStats list) =
    match List.tryFind (fun u -> u.Power >= a) xs with
    | Some u -> u.Power >= a
    | None -> not (anyUnit (fun u -> u.Power >= a) xs)

[<Prove>]
let singletonDamage armor (units: UnitStats list) =
    Prove.Assume(units.Length = 1)
    let x = units.Head
    damageFromUnits armor units = (if x.Hp > 0 && x.Power > armor then 1 else 0)

[<ProveFails("returns false")>]
let ignoresMap (xs: int list) =
    Prove.Assume(xs.Length = 1 && xs.Head = 1)
    let n = xs |> List.filter positive |> List.map ((+) 1) |> List.fold (+) 0
    n = 1

[<ProveFails("skipped: an assumption inside a quantified predicate")>]
let hiddenMapper (xs: int list) =
    let f = forward (fun x -> Prove.Assume(x <> 0); x) ((+) 1)
    let _ = xs |> List.filter (fun x -> x >= 0) |> List.map f
    false

module Battle =
    type Turn = Ready | Hit
    type Command = Attack of int | Reset
    let step state command =
        match command with
        | Attack armor ->
            let n = pipeline positive (bindFirst hit armor) [0; 2; 3]
            if n > 0 then Hit else state
        | Reset -> Ready

    [<global.StateMachine(nameof step, nameof Turn.Ready)>]
    let blocked (before: Turn) cmd (after: Turn) =
        match cmd with
        | Attack n when n >= 3 -> before = after
        | _ -> true

    [<global.StateMachine(nameof step, nameof Turn.Ready); ProveFails("transition rule fails")>]
    let wrongBlock (before: Turn) cmd (after: Turn) =
        match cmd with
        | Attack 2 -> before = after
        | _ -> true
