module Expenses

type UserId = uint64
type Status = Draft | Pending | Rejected | Approved
type Expense = { Status: Status; Requester: UserId; Approver: UserId }
type Command = Submit of UserId | Reject of UserId | Reopen of UserId | Approve of UserId

let initial () = { Status = Draft; Requester = 0UL; Approver = 0UL }

let apply state command =
    match state.Status, command with
    | Draft, Submit who -> { state with Status = Pending; Requester = who }
    | Pending, Reject who when who <> state.Requester -> { state with Status = Rejected }
    | Rejected, Reopen _ -> { state with Status = Pending }
    | Pending, Approve who when who <> state.Requester ->
        { state with Status = Approved; Approver = who }
    | _ -> state

[<StateMachine(nameof apply, nameof initial)>]
let separation (state: Expense) =
    state.Status <> Approved || state.Requester <> state.Approver

[<StateMachine(nameof apply, nameof initial, nameof Command.Submit)>]
let requiresSubmit (state: Expense) seen = state.Status <> Approved || seen

[<StateMachine(nameof apply, nameof initial)>]
let preservesRequester (before: Expense) (cmd: Command) (after: Expense) =
    before.Status = Draft || before.Requester = after.Requester

// The bug affects only reopened requests. The requester must remain
// independently observable even if the transition forgets its guard.
type Tracked = { Status: Status; Requester: UserId; Approver: UserId; Reviewer: UserId; Reopened: bool }

let start () =
    { Status = Draft; Requester = 0UL; Approver = 0UL; Reviewer = 0UL; Reopened = false }

let broken state command =
    match state.Status, command with
    | Draft, Submit who -> { state with Status = Pending; Requester = who }
    | Pending, Reject who when who <> state.Requester ->
        { state with Status = Rejected; Reviewer = who }
    | Rejected, Reopen who when who <> state.Requester && who <> state.Reviewer ->
        { state with Status = Pending; Reopened = true; Reviewer = who }
    | Pending, Approve who when who <> (if state.Reopened then state.Reviewer else state.Requester) ->
        { state with Status = Approved; Approver = who }
    | _ -> state

[<StateMachine(nameof broken, nameof start)>]
let selfApproval (state: Tracked) =
    state.Status <> Approved || state.Requester <> state.Approver

[<StateMachine(nameof broken, nameof start)>]
let invalidEdge (before: Tracked) (cmd: Command) (after: Tracked) =
    before.Status <> Pending || after.Status <> Approved || before.Requester <> after.Approver

let special (state: Expense) command =
    match state.Status, command with
    | Pending, Approve who when who = 9223372036854775825UL && who = state.Requester ->
        { state with Status = Approved; Approver = who }
    | _ -> apply state command

[<StateMachine(nameof special, nameof initial)>]
let rareBypass (state: Expense) =
    state.Status <> Approved || state.Requester <> state.Approver

// An arbitrary all-equal record need not be a reachable draft.
[<StateMachine(nameof apply, nameof initial)>]
let emptyDraft (state: Expense) =
    state.Status <> Draft || state.Requester = 0UL

// One ID alone has no equality pairs. The classifier still has to
// check safety for every value, including the last unsigned value.
type Owner = { Id: UserId }
let nobody () = { Id = 0UL }
let replace state command =
    match command with Submit who -> { Id = who } | _ -> state

[<StateMachine(nameof replace, nameof nobody)>]
let lastId (state: Owner) = state.Id <> System.UInt64.MaxValue
