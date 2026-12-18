module Orders

module Sales =
    type Status = Pending | Paid of amount:int | Shipped of amount:int | Cancelled
    type Command = Pay of amount:int * confirmed:bool | Ship | Cancel | Retry

    let apply state command =
        match state, command with
        | Pending, Pay (amount, true) when amount > 0 -> Paid amount
        | Pending, Cancel -> Cancelled
        | Paid amount, Ship -> Shipped amount
        | _ -> state

    [<StateMachine(nameof apply, nameof Status.Pending, nameof Command.Pay)>]
    let shipmentRequiresPayment state seen =
        match state with
        | Shipped _ -> seen
        | _ -> true

    [<StateMachine(nameof apply, nameof Status.Pending)>]
    let onlyPaidCanShip before command after =
        match before, command, after with
        | Shipped _, _, _ -> true
        | Paid paid, Ship, Shipped shipped when paid = shipped -> true
        | _, _, Shipped _ -> false
        | _ -> true

    [<StateMachine(nameof apply, nameof Status.Pending)>]
    let positiveAmount state =
        match state with
        | Paid amount | Shipped amount -> amount > 0
        | _ -> true

    [<StateMachine(nameof apply, nameof Status.Pending)>]
    let rejectsUnconfirmed before command after =
        match before, command, after with
        | Pending, Pay (_, false), Pending -> true
        | Pending, Pay (_, false), _ -> false
        | _ -> true

    let broken state command =
        match state, command with
        | Pending, Pay (amount, true) when amount >= 0 -> Paid amount
        | _ -> apply state command

    [<StateMachine(nameof broken, nameof Status.Pending)>]
    let zeroPayment state = positiveAmount state

    [<StateMachine(nameof broken, nameof Status.Pending)>]
    let zeroShipment state =
        match state with
        | Shipped 0 -> false
        | _ -> true

    [<StateMachine(nameof apply, nameof Status.Pending)>]
    let acceptsExactlyConfirmedPositivePayments before command after =
        match before, command, after with
        | Pending, Pay (amount, confirmed), Paid stored ->
            confirmed && amount > 0 && stored = amount
        | Pending, Pay (amount, confirmed), Pending ->
            not confirmed || amount <= 0
        | Pending, Pay _, _ -> false
        | _ -> true

    type Payment = { Amount: int64; Confirmed: bool }
    type Action = Submit of Payment | Abort
    type Phase = Open | Accepted of Payment

    let submit state command =
        match state, command with
        | Open, Submit p when p.Confirmed && p.Amount > 0L -> Accepted p
        | _ -> state

    [<StateMachine(nameof submit, nameof Phase.Open)>]
    let validPayment state =
        match state with
        | Accepted p -> p.Confirmed && p.Amount > 0L
        | _ -> true

    [<StateMachine(nameof submit, nameof Phase.Open)>]
    let priorPayment before (_: Action) (_: Phase) =
        match before with
        | Accepted p -> p.Amount > 0L
        | _ -> true

    [<StateMachine(nameof submit, nameof Phase.Open)>]
    let rejectsFortyTwo state =
        match state with
        | Accepted p -> p.Amount <> 42L
        | _ -> true

module Guards =
    type Status = Ready | Approved of reference:string * amount:int64
    type Command = Authorize of reference:string * amount:int64 | Reset

    let authorize state command =
        match command with
        | Authorize (reference, amount) when reference = "paid" && amount > 0L ->
            Approved (reference, amount)
        | Reset -> Ready
        | _ -> state

    [<StateMachine(nameof authorize, nameof Status.Ready)>]
    let checkedGuard state =
        match state with
        | Approved (reference, amount) -> reference = "paid" && amount > 0L
        | Ready -> true

    [<StateMachine(nameof authorize, nameof Status.Ready)>]
    let noReference state =
        match state with
        | Approved (_, 42L) -> false
        | _ -> true

    type Balance = Empty | Available of decimal
    type Request = Deposit of decimal | Withdraw

    let deposit state request =
        match request with
        | Deposit value when value > 0M -> Available value
        | _ -> state

    [<StateMachine(nameof deposit, nameof Balance.Empty)>]
    let positiveBalance state =
        match state with
        | Available value -> value > 0M
        | Empty -> true

module History =
    type Status = Empty | Stored of int | Released
    type Command = Save of int | Release of int | Retry

    let apply state command =
        match state, command with
        | Empty, Save value when value > 0 -> Stored value
        | Stored value, Release key when value = key -> Released
        | _ -> state

    [<StateMachine(nameof apply, nameof Status.Empty, nameof Command.Save)>]
    let releaseNeedsSave state seen = state <> Released || seen

    [<StateMachine(nameof apply, nameof Status.Empty)>]
    let differentKeyCannotRelease before command after =
        match before, command with
        | Stored value, Release key when value <> key -> after <> Released
        | _ -> true

    let broken state command =
        match state, command with
        | Stored 42, Release -7 -> Released
        | _ -> apply state command

    [<StateMachine(nameof broken, nameof Status.Empty)>]
    let wrongKey before command after = differentKeyCannotRelease before command after

    let initial () = Stored 42

    [<StateMachine(nameof apply, nameof initial)>]
    let validStart state =
        match state with
        | Stored value -> value > 0
        | _ -> true

    [<StateMachine(nameof apply, nameof initial)>]
    let badStart state = state <> Stored 42

    // Inferring the guard on Stored lets the edge proof close.
    [<StateMachine(nameof apply, nameof Status.Empty)>]
    let withoutInvariant before (_: Command) (_: Status) =
        match before with
        | Stored -1 -> false
        | _ -> true

    let validState state =
        match state with
        | Stored value -> value > 0
        | _ -> true

    [<StateMachine(nameof apply, nameof Status.Empty)>]
    [<Invariant(nameof validState)>]
    let needsStrongerInvariant before command after =
        withoutInvariant before command after

    // The helper must hold even at the empty prefix of an edge spec.
    let invalidStart () = Stored -1

    [<StateMachine(nameof apply, nameof invalidStart)>]
    let invalidSeed before command after =
        match before, command, after with
        | Stored -1, Release -1, Released -> false
        | _ -> true

    let saveEven state command =
        match command with
        | Save value when value % 2 = 0 -> Stored value
        | _ -> state

    // Bounds cannot express parity. Stored 3 must remain hypothetical.
    [<StateMachine(nameof saveEven, nameof Status.Empty)>]
    let needsParity before (_: Command) (_: Status) =
        match before with
        | Stored 3 -> false
        | _ -> true

    let isEven = function Stored value -> value % 2 = 0 | _ -> true

    [<StateMachine(nameof saveEven, nameof Status.Empty); Invariant(nameof isEven)>]
    let checkedParity before command after = needsParity before command after

    [<StateMachine(nameof apply, nameof invalidStart)>]
    [<Invariant(nameof validState)>]
    let failsInitially (_: Status) (_: Command) (_: Status) = true

    let excludesFortyTwo state =
        match state with
        | Stored 42 -> false
        | _ -> true

    [<StateMachine(nameof apply, nameof Status.Empty, nameof Command.Save)>]
    [<Invariant(nameof validState); Invariant(nameof excludesFortyTwo)>]
    let failsOnSave state seen = releaseNeedsSave state seen

    [<StateMachine(nameof broken, nameof Status.Empty)>]
    [<Invariant(nameof validState)>]
    let stillWrong before command after = differentKeyCannotRelease before command after

    let restrict state =
        Prove.Assume(validState state)
        true

    [<StateMachine(nameof apply, nameof Status.Empty)>]
    [<Invariant(nameof restrict)>]
    let cannotAssume (_: Status) = true

    [<StateMachine(nameof apply, nameof Status.Empty)>]
    [<Invariant("missing")>]
    let unknownHelper (_: Status) = true

    let bypass state command =
        match state, command with
        | Empty, Retry -> Released
        | _ -> apply state command

    [<StateMachine(nameof bypass, nameof Status.Empty, nameof Command.Save)>]
    let missingSave state seen = releaseNeedsSave state seen

module Nested =
    type Price = Free | Quoted of int64
    type Command = Pay of Price * int option | Void
    type State = Unpaid | Paid of int64

    let apply state command =
        match command with
        | Pay (Quoted amount, Some limit) when amount > 0L && amount <= int64 limit -> Paid amount
        | _ -> state

    [<StateMachine(nameof apply, nameof State.Unpaid)>]
    let withinLimit state =
        match state with
        | Paid amount -> amount > 0L && amount <= int64 System.Int32.MaxValue
        | _ -> true

module Limits =
    type State = Empty | Accepted of amount:int64
    type Command = Offer of int64 | Clear

    let apply state command =
        match command with
        | Offer value when value >= -17L && value < 5000000000L -> Accepted value
        | Clear -> Empty
        | _ -> state

    [<StateMachine(nameof apply, nameof State.Empty)>]
    let priorInRange before (_: Command) (_: State) =
        match before with
        | Accepted value -> value >= -17L && value < 5000000000L
        | _ -> true

module SearchDepth =
    type State = Count of int | Failed
    type Command = Advance | Finish

    let initial () = Count 0
    let next () = Count 1

    let apply state command =
        match state, command with
        | Count 6, Finish -> Failed
        | Count n, Advance -> Count (n + 1)
        | _ -> state

    // Six advances followed by Finish really do fail. The predecessor
    // alone cannot refute the rule, and the search cannot prove it.
    [<StateMachine(nameof apply, nameof initial, nameof Command.Advance)>]
    let beyondSearch state seen =
        match state with
        | Failed -> not seen
        | _ -> true

    [<StateMachine(nameof apply, nameof next, nameof Command.Advance)>]
    let atSearchLimit state seen = beyondSearch state seen

module Withdrawals =
    type Payment = { Amount: int }
    type Status =
        | Empty
        | Held of amount:int * balance:int
        | Approved of payment:Payment * limit:int64
    type Command = Hold of int * int | Approve of Payment * int64 | Reset

    let apply state command =
        match command with
        | Hold (amount, balance) when amount > 0 && amount <= balance ->
            Held (amount, balance)
        | Approve (payment, limit) when payment.Amount > 0 && int64 payment.Amount <= limit ->
            Approved (payment, limit)
        | Reset -> Empty
        | _ -> state

    [<StateMachine(nameof apply, nameof Status.Empty)>]
    let heldWithinBalance before (_: Command) (_: Status) =
        match before with
        | Held (amount, balance) -> amount <= balance
        | _ -> true

    [<StateMachine(nameof apply, nameof Status.Empty)>]
    let approvedWithinLimit before (_: Command) (_: Status) =
        match before with
        | Approved (payment, limit) -> payment.Amount > 0 && int64 payment.Amount <= limit
        | _ -> true

    let broken state command =
        match command with
        | Approve ({ Amount = 11 } as payment, 10L) -> Approved (payment, 10L)
        | _ -> apply state command

    [<StateMachine(nameof broken, nameof Status.Empty)>]
    let overLimit before command after =
        match command with
        | Reset -> approvedWithinLimit before command after
        | _ -> true

module Receipts =
    type Payment = { Amount: int }
    type Receipt = { Payment: Payment }
    type State = Start | Saved of receipt:Receipt
    type Command = Save of int | Clear

    let apply state command =
        match command with
        | Save n when n > 0 -> Saved { Payment = { Amount = n } }
        | Clear -> Start
        | _ -> state

    [<StateMachine(nameof apply, nameof State.Start)>]
    let nestedAmount before (_: Command) (_: State) =
        match before with
        | Saved r -> r.Payment.Amount > 0
        | _ -> true

    let invalid () = Saved { Payment = { Amount = 0 } }

    [<StateMachine(nameof apply, nameof invalid)>]
    let brokenSeed before command after =
        match command with
        | Clear -> nestedAmount before command after
        | _ -> true

module Prices =
    type Price = Free | Quoted of amount:int
    type Phase = Open | Held of price:Price * limit:int
    type Request = Quote of int * int | Grant | Discard

    let apply state command =
        match command with
        | Quote (amount, limit) when amount > 0 && amount <= limit -> Held (Quoted amount, limit)
        | Grant -> Held (Free, 0)
        | Discard -> Open
        | _ -> state

    [<StateMachine(nameof apply, nameof Phase.Open)>]
    let quotedPrice before (_: Request) (_: Phase) =
        match before with
        | Held (Quoted n, limit) -> n > 0 && n <= limit
        | _ -> true

module Pairs =
    type Money = { Value: int }
    type Phase = Open | Held of low:Money * high:Money
    type Request = Offer of int * int | Same of int | Clear

    let apply state command =
        match command with
        | Offer (a, b) when a < b -> Held ({ Value = a }, { Value = b })
        | Same n ->
            let p = { Value = n }
            Held (p, p)
        | Clear -> Open
        | _ -> state

    [<StateMachine(nameof apply, nameof Phase.Open)>]
    let nestedPair before (_: Request) (_: Phase) =
        match before with
        | Held (low, high) -> low.Value <= high.Value
        | _ -> true

    [<StateMachine(nameof apply, nameof Phase.Open)>]
    let strictPair before command (_: Phase) =
        match before, command with
        | Held (low, high), Clear when low.Value = 4 -> low.Value < high.Value
        | _ -> true

module Approvals =
    type State = Open | Approved of requester:uint64 * approver:uint64
    type Command = Approve of uint64 * uint64 | Retry

    let apply state command =
        match command with
        | Approve (a, b) when a <> b -> Approved (a, b)
        | _ -> state

    [<StateMachine(nameof apply, nameof State.Open)>]
    let separatePeople before (_: Command) (_: State) =
        match before with
        | Approved (a, b) -> a <> b
        | _ -> true

    let broken state command =
        match command with
        | Approve (42UL, 42UL) -> Approved (42UL, 42UL)
        | _ -> apply state command

    [<StateMachine(nameof broken, nameof State.Open)>]
    let selfApproval before command after =
        command <> Retry || separatePeople before command after

module Invoices =
    type State = Open | Partial of total:int * paid:int * remaining:int
    type Command = Charge of int * int | Retry
    let apply state command =
        match command with
        | Charge (total, paid) when paid >= 0 && paid <= total ->
            Partial (total, paid, total - paid)
        | _ -> state

    [<StateMachine(nameof apply, nameof State.Open)>]
    let balanced before (_: Command) (_: State) =
        match before with
        | Partial (total, paid, remaining) -> int64 remaining = int64 total - int64 paid
        | _ -> true

    let broken state command =
        match command with
        | Charge (10, 4) -> Partial (10, 4, 7)
        | _ -> apply state command

    [<StateMachine(nameof broken, nameof State.Open)>]
    let wrongChange before command after = command <> Retry || balanced before command after

module Matching =
    type Currency = EUR | USD
    type Payment = { OrderId: System.Guid; Code: string; Currency: Currency }
    type State = Open | Paid of orderId:System.Guid * code:string * currency:Currency * payment:Payment
    type Command = Pay of System.Guid * string * Currency * Payment | Retry

    let apply state command =
        match command with
        | Pay (id, code, currency, p) when p.OrderId = id && p.Code = code && p.Currency = currency ->
            Paid (id, code, currency, p)
        | _ -> state

    [<StateMachine(nameof apply, nameof State.Open)>]
    let sameOrder before (_: Command) (_: State) =
        match before with
        | Paid (id, code, currency, p) -> p.OrderId = id && p.Code = code && p.Currency = currency
        | _ -> true

module NestedRole =
    type Role = Admin | User
    type State = Pending | Granted of Role
    type Command = Issue of int * Role | Retry

    let apply state command =
        match command with
        | Issue (42, Admin) -> Granted Admin
        | _ -> state

    [<StateMachine(nameof apply, nameof State.Pending)>]
    let noAdmin state = match state with Granted Admin -> false | _ -> true

module PackedMoney =
    type Money = { Amount: int }
    type State = Empty | Held of int
    type Command = Set of Money option | Reset
    let apply state command =
        match command with
        | Set (Some m) when m.Amount > 0 -> Held m.Amount
        | _ -> state

    [<StateMachine(nameof apply, nameof State.Empty)>]
    let positive state = match state with Held n -> n > 0 | _ -> true

    [<StateMachine(nameof apply, nameof State.Empty)>]
    let neverSeven state = state <> Held 7

    type Reply = Submit of Result<Money,Money>
    let respond state (Submit result) =
        match result with
        | Ok m when m.Amount > 0 -> Held m.Amount
        | Error m when m.Amount = 0 -> Held 1
        | _ -> state

    [<StateMachine(nameof respond, nameof State.Empty)>]
    let positiveReply state = positive state

    [<StateMachine(nameof respond, nameof State.Empty)>]
    let neverOkSeven state = state <> Held 7

    [<StateMachine(nameof respond, nameof State.Empty)>]
    let noErrorZero (before: State) (Submit result) (after: State) =
        match result with
        | Error m when m.Amount = 0 -> after = before
        | _ -> true

module TagData =
    type State = Start | Bad
    type Command = SetTag of tag:int
    let apply state (SetTag tag) = if tag = 42 then Bad else state

    let seed () = State.Start

    [<StateMachine(nameof apply, nameof seed)>]
    let notFortyTwo state = state <> Bad

    let Start () = Bad

    [<StateMachine(nameof apply, nameof Start)>]
    let ambiguousSeed state = state <> Bad

module FiniteInitial =
    type State = Open | Closed
    type Command = Close | Retry
    let initial () = Closed
    let apply state command = if command = Close then Closed else state

    [<StateMachine(nameof apply, nameof initial)>]
    let staysClosed state = state = Closed

    [<StateMachine(nameof apply, nameof initial)>]
    let startsOpen state = state = Open
