module OrderStates

type Status = Pending = 0 | Paid = 1 | Shipped = 2 | Cancelled = 3 | Refunded = 4
type Command = Pay = 0 | Ship = 1 | Cancel = 2 | Refund = 3

let apply (state: Status) (command: Command) =
    match command with
    | Command.Pay when state = Status.Pending -> Status.Paid
    | Command.Ship when state = Status.Paid -> Status.Shipped
    | Command.Cancel when state = Status.Pending -> Status.Cancelled
    | Command.Refund when state = Status.Paid -> Status.Refunded
    | _ -> state

[<Prove>]
let onlyPaidShips (state: Status) (command: Command) =
    apply state command <> Status.Shipped || state = Status.Shipped ||
    (state = Status.Paid && command = Command.Ship)

[<Prove>]
let cancelledStaysCancelled (commands: Command[]) =
    Array.fold apply Status.Cancelled commands = Status.Cancelled

[<Prove>]
let cannotShipWithoutPayment (commands: Command list) =
    Prove.Assume(List.forall (fun c -> c <> Command.Pay) commands)
    let result = List.fold apply Status.Pending commands
    result = Status.Pending || result = Status.Cancelled

[<Prove>]
let terminalState (start: Status) (commands: Command[]) =
    Prove.Assume(start = Status.Cancelled || start = Status.Shipped || start = Status.Refunded)
    Array.fold apply start commands = start

type History = { State: Status; PaymentSeen: bool }

[<Prove>]
let shipmentRequiresPayment (commands: Command[]) =
    let result =
        commands |> Array.fold (fun h c ->
            { State = apply h.State c; PaymentSeen = h.PaymentSeen || c = Command.Pay }
        ) { State = Status.Pending; PaymentSeen = false }
    result.State <> Status.Shipped || result.PaymentSeen

[<ProveFails("skipped: fold invariant inconclusive")>]
let forgotPayment (commands: Command[]) =
    let result =
        commands |> Array.fold (fun h c ->
            { State = apply h.State c; PaymentSeen = h.PaymentSeen }
        ) { State = Status.Pending; PaymentSeen = false }
    result.State <> Status.Shipped || result.PaymentSeen

[<Prove>]
let paidThenShip () =
    [Command.Pay; Command.Ship] |> List.fold apply Status.Pending = Status.Shipped

[<Prove>]
let refundThenShip () =
    [Command.Pay; Command.Refund; Command.Ship] |> List.fold apply Status.Pending = Status.Refunded

[<ProveFails("returns false")>]
let paymentAlwaysShips () =
    [Command.Ship; Command.Pay] |> List.fold apply Status.Pending = Status.Shipped

[<ProveFails("skipped: fold invariant inconclusive")>]
let cannotReachShipment (commands: Command[]) =
    Array.fold apply Status.Pending commands <> Status.Shipped

[<ProveFails("skipped: fold invariant inconclusive")>]
let unnamedResult (commands: Command[]) =
    Array.fold (fun s c -> if c = Command.Cancel then enum<Status> 99 else s) Status.Pending commands <> enum<Status> 99

[<ProveFails("returns false")>]
let unnamedSeed () =
    List.fold apply (enum<Status> 99) [Command.Pay] <> enum<Status> 99

type Stage = Failed = -1y | Waiting = 0y | Posted = 7y | Done = 7y

[<Prove>]
let sparseStates (commands: Command[]) =
    let result = Array.fold (fun s c -> if c = Command.Cancel then Stage.Failed else s) Stage.Waiting commands
    result = Stage.Waiting || result = Stage.Failed

let unsafeApply (state: Status) (command: Command) =
    Prove.Assume(command <> Command.Ship)
    apply state command

[<ProveFails("skipped: fold requires a read-only accumulator function")>]
let cannotAssumeAwayShipment (commands: Command[]) =
    Array.fold unsafeApply Status.Pending commands <> Status.Shipped

[<Prove>]
let inlineCommands (commands: Command list) =
    let result =
        commands |> List.fold (fun s c ->
            match c with
            | Command.Pay -> Status.Paid
            | Command.Ship -> Status.Shipped
            | Command.Cancel -> Status.Cancelled
            | Command.Refund -> Status.Refunded
            | _ -> s
        ) Status.Pending
    result >= Status.Pending && result <= Status.Refunded
