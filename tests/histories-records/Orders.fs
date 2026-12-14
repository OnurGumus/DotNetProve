module Requests

type Person = Alice | Bob
type Status = Draft | Pending | Approved
type Request = { Status: Status; Requester: Person; Approver: Person; Signed: bool }
type Command = Submit of Person | Approve of Person | Reset

let initial () =
    { Status = Draft; Requester = Alice; Approver = Alice; Signed = false }

let apply state command =
    match state.Status, command with
    | Draft, Submit who -> { state with Status = Pending; Requester = who }
    | Pending, Approve who when who <> state.Requester ->
        { state with Status = Approved; Approver = who; Signed = true }
    | _, Reset -> initial ()
    | _ -> state

[<StateMachine(nameof apply, nameof initial)>]
let separation (state: Request) =
    state.Status <> Approved || state.Requester <> state.Approver

[<StateMachine(nameof apply, nameof initial)>]
let signed (state: Request) = state.Signed = (state.Status = Approved)

[<StateMachine(nameof apply, nameof initial, nameof Command.Submit)>]
let submitted (state: Request) seen = state.Status <> Approved || seen

[<StateMachine(nameof apply, nameof initial)>]
let sameRequester (before: Request) (cmd: Command) (after: Request) =
    after.Status <> Approved || before.Requester = after.Requester

let broken state command =
    match state.Status, command with
    | Pending, Approve Alice ->
        { state with Status = Approved; Approver = Alice; Signed = true }
    | _ -> apply state command

[<StateMachine(nameof broken, nameof initial)>]
let selfApproval (state: Request) =
    state.Status <> Approved || state.Requester <> state.Approver

[<StateMachine(nameof broken, nameof initial)>]
let cannotApproveSelf (before: Request) (cmd: Command) (after: Request) =
    before.Status <> Pending || after.Status <> Approved || before.Requester <> after.Approver

[<StateMachine(nameof apply, nameof initial)>]
let alreadySubmitted (state: Request) = state.Status <> Draft

let pendingBob () = { initial () with Status = Pending; Requester = Bob }

[<StateMachine(nameof apply, nameof pendingBob, "Approve(Alice)")>]
let secondPerson (state: Request) seen = state.Status <> Approved || state.Requester <> Bob || seen

[<StateMachine(nameof apply, nameof pendingBob, nameof Command.Submit)>]
let pendingAtStart (state: Request) seen = state.Status <> Approved || seen

let missing () : Request = Unchecked.defaultof<Request>

[<StateMachine(nameof apply, nameof missing)>]
let missingInitial (state: Request) = true

let invalid (state: Request) cmd =
    match cmd with
    | Reset -> { state with Approver = Unchecked.defaultof<Person> }
    | _ -> state

[<StateMachine(nameof invalid, nameof initial)>]
let invalidField (state: Request) = true

let forget (state: Request) cmd =
    match cmd with
    | Reset -> Unchecked.defaultof<Request>
    | _ -> state

[<StateMachine(nameof forget, nameof initial)>]
let invalidRecord (state: Request) = true

[<StateMachine(nameof apply, "unknown")>]
let badStart (state: Request) = true

type Mutable = { mutable Ready: bool }
let mutableStart () = { Ready = false }
let change (state: Mutable) (cmd: Command) = state

[<StateMachine(nameof change, nameof mutableStart)>]
let mutableState (state: Mutable) = true

type Description = { Name: string }
let named () = { Name = "First" }
let rename (state: Description) (cmd: Command) = state

[<StateMachine(nameof rename, nameof named)>]
let stringState (state: Description) = true

type Phase = Pending = -1L | Done = 2L
type Flag = { Phase: Phase; Ready: bool }
type Signal = Go = 0 | Cancel = 1
let start () = { Phase = Phase.Pending; Ready = false }

let progress state signal =
    if signal = Signal.Go then { Phase = Phase.Done; Ready = true }
    elif int signal = 42 then { state with Phase = LanguagePrimitives.EnumOfValue 42L }
    else state

[<StateMachine(nameof progress, nameof start)>]
let knownPhases (state: Flag) = state.Phase = Phase.Pending || state.Phase = Phase.Done

[<StateMachine(nameof progress, nameof start, nameof Signal.Go)>]
let readyRequiresGo (state: Flag) seen = not state.Ready || seen

[<StateMachine(nameof apply, nameof initial)>]
let resetRestoresInitial (before: Request) (cmd: Command) (after: Request) =
    match cmd with Reset -> after = initial () | _ -> true

[<StateMachine(nameof apply, nameof initial)>]
let changedReference (before: Request) (cmd: Command) (after: Request) =
    before.Status = after.Status || not (LanguagePrimitives.PhysicalEquality before after)

let limited () =
    Prove.Assume(false)
    initial ()

[<StateMachine(nameof apply, nameof limited)>]
let restricted (state: Request) = false
