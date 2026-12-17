module Orders

open System.Collections.Generic

type State = Pending | Paid of byte | Shipped of byte
type Command = Pay of byte | Ship | Reset

let apply state command =
    match state, command with
    | Pending, Pay n when n > 0uy && n <= 3uy -> Paid n
    | Paid n, Ship -> Shipped n
    | _, Reset -> Pending
    | _ -> state

[<StateMachine(nameof apply, nameof State.Pending, nameof Command.Pay)>]
let paidFirst state seen =
    match state with Shipped _ -> seen | _ -> true

[<StateMachine(nameof apply, nameof State.Pending, nameof Command.Ship)>]
let shippedFirst state seen =
    match state with Paid _ -> seen | _ -> true

[<StateMachine(nameof apply, nameof State.Pending)>]
let positive state =
    match state with Shipped n -> n > 0uy | _ -> true

[<StateMachine(nameof apply, nameof State.Pending)>]
let strict state =
    match state with Shipped n -> n < 3uy | _ -> true

[<StateMachine(nameof apply, nameof State.Pending)>]
let keepsAmount before command after =
    match before, command, after with
    | Paid n, Ship, Shipped m -> n = m
    | _ -> true

// Both observations are cumulative, even for commands ignored by apply.
let key (s, paid, shipped) = sprintf "%A.%b.%b" s paid shipped
let commands = [ Ship; Reset ] @ List.map Pay [0uy .. 255uy]
let reached = HashSet<State * bool * bool>()
let todo = Queue<State * bool * bool>()
let visit node = if reached.Add node then todo.Enqueue node
visit (Pending, false, false)
while todo.Count > 0 do
    let (s, paid, shipped) as node = todo.Dequeue()
    for c in commands do
        let t = apply s c
        let p = paid || (match c with Pay _ -> true | _ -> false)
        let h = shipped || c = Ship
        let next = t, p, h
        visit next
        let label = match c with Pay n -> $"Pay({n})" | _ -> string c
        printfn "%s|%s|%s|%b|%b|%b|%b|%b" (key node) label (key next)
            (paidFirst t p) (shippedFirst t h) (positive t) (strict t) (keepsAmount s c t)
