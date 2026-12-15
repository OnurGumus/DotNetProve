module Orders

type Status = Pending = 0 | Paid = 1 | Shipped = 2 | Cancelled = 3 | Refunded = 4
type Command = Pay = 0 | Ship = 1 | Cancel = 2 | Refund = 3 | Retry = 4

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
