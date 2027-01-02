module UnionOrders

type Status = Pending | Paid | Shipped | Cancelled | Refunded
type Command = Pay | Ship | Cancel | Refund | Retry

let apply state command =
    match state, command with
    | Status.Pending, Command.Pay -> Status.Paid
    | Status.Pending, Command.Cancel -> Status.Cancelled
    | Status.Paid, Command.Ship -> Status.Shipped
    | Status.Paid, Command.Refund -> Status.Refunded
    | _ -> state

[<StateMachine(nameof apply, nameof Status.Pending, nameof Command.Pay)>]
let shipmentRequiresPayment (state: Status) paymentSeen =
    state <> Status.Shipped || paymentSeen

[<StateMachine(nameof apply, nameof Status.Pending)>]
let onlyPaidCanShip (before: Status) (command: Command) (after: Status) =
    after <> Status.Shipped || before = Status.Shipped ||
    (before = Status.Paid && command = Command.Ship)

[<StateMachine(nameof apply, nameof Status.Cancelled)>]
let cancelledStaysCancelled (state: Status) = state = Status.Cancelled

let broken state command =
    match state, command with
    | Status.Cancelled, Command.Retry -> Status.Paid
    | _ -> apply state command

[<StateMachine(nameof broken, nameof Status.Pending, nameof Command.Pay)>]
let unpaidShipment (state: Status) paymentSeen =
    state <> Status.Shipped || paymentSeen

[<StateMachine(nameof broken, nameof Status.Pending)>]
let cannotReopen (before: Status) (_command: Command) (after: Status) =
    before <> Status.Cancelled || after = Status.Cancelled

[<StateMachine(nameof apply, nameof Status.Pending)>]
let alreadyPaid (state: Status) = state <> Status.Pending

type Door = Open | Closed
type Button = Push | Pull

let move door button =
    match button with
    | Push -> Closed
    | Pull -> door

[<StateMachine(nameof move, nameof Door.Closed)>]
let locked (door: Door) = door = Closed

let mixed (door: Door) (command: Command) =
    if command = Command.Pay then Door.Open else door

[<StateMachine(nameof mixed, nameof Door.Closed, nameof Command.Pay)>]
let paidEntry (door: Door) paid = door = Closed || paid

let invalid (door: Door) (button: Button) =
    if button = Push then Unchecked.defaultof<Door> else door

[<StateMachine(nameof invalid, nameof Door.Open)>]
let validDoor (door: Door) = true

type Request = Unlock of bool | Lock

let unlock door request =
    match request with
    | Unlock true -> Open
    | Lock -> Closed
    | _ -> door

[<StateMachine(nameof unlock, nameof Door.Closed)>]
let checkPayload (door: Door) = door = Closed

type Phase = Ready = 0 | Done = 1

let finish (phase: Phase) (button: Button) =
    if button = Push then Phase.Done else phase

[<StateMachine(nameof finish, nameof Phase.Ready, nameof Button.Push)>]
let pushed (phase: Phase) seen = phase <> Phase.Done || seen

let resetDoor (_: Door) (target: Door) = target

[<StateMachine(nameof resetDoor, nameof Door.Open, nameof Door.Closed)>]
let closeWasRequested (door: Door) seen = door <> Closed || seen

[<StateMachine(nameof move, "Missing")>]
let badStart (door: Door) = true

[<StateMachine(nameof move, nameof Door.Open, "Missing")>]
let badCommand (door: Door) (seen: bool) = true

[<Struct>]
type Toggle = On | Off

let toggle (door: Door) (signal: Toggle) =
    match signal with On -> Open | Off -> Closed

[<StateMachine(nameof toggle, nameof Door.Closed)>]
let checkStruct (door: Door) = true

[<NoEquality; NoComparison; RequireQualifiedAccess>]
type Light = Red | Green

type Tick = Tick

let advance (light: Light) (tick: Tick) =
    match light with
    | Light.Red -> Light.Green
    | Light.Green -> light

[<StateMachine(nameof advance, nameof Light.Red, nameof Tick.Tick)>]
let greenAfterTick (light: Light) seen =
    match light with Light.Red -> not seen | Light.Green -> seen

let mapStep state command =
    let entries = Map.empty |> Map.add 1 10 |> Map.add 2 20
    match state, command with
    | Status.Pending, Command.Ship when fst (Map.minKeyValue entries) = 2 -> Status.Shipped
    | Status.Pending, Command.Cancel when fst (Map.maxKeyValue entries) = 1 -> Status.Cancelled
    | Status.Pending, Command.Pay when fst (Map.minKeyValue entries) = 1 -> Status.Paid
    | _ -> state

[<StateMachine(nameof mapStep, nameof Status.Pending)>]
let validExtrema (state: Status) = state <> Status.Shipped && state <> Status.Cancelled

type Grade = Clerk = 0 | Manager = 1 | Lead = 1
type Authorize = Approve of Grade | ``Manual!Review``

let authorize state command =
    match state, command with
    | Status.Pending, Approve Grade.Manager -> Status.Paid
    | Status.Paid, ``Manual!Review`` -> Status.Shipped
    | _ -> state
