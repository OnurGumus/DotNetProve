module Approvals

type Status = Draft | Pending | Approved | Rejected
type Role = Clerk | Manager
type DocumentType = Invoice | Receipt
type Command = Submit of DocumentType | Approve of Role | Reject

let apply state command =
    match state, command with
    | Draft, Submit Invoice -> Pending
    | Pending, Approve Manager -> Approved
    | Pending, Reject -> Rejected
    | _ -> state

[<StateMachine(nameof apply, nameof Status.Draft, "Approve(Manager)")>]
let requiresManager (state: Status) seen = state <> Approved || seen

[<StateMachine(nameof apply, nameof Status.Draft, nameof Command.Submit)>]
let requiresSubmission (state: Status) seen = state <> Approved || seen

[<StateMachine(nameof apply, nameof Status.Draft)>]
let onlyManager (before: Status) (command: Command) (after: Status) =
    match command with
    | Approve Manager -> true
    | _ -> after <> Approved || before = Approved

let broken state command =
    match state, command with
    | Pending, Approve Clerk -> Approved
    | _ -> apply state command

[<StateMachine(nameof broken, nameof Status.Draft, "Approve(Manager)")>]
let bypass (state: Status) seen = state <> Approved || seen

[<StateMachine(nameof broken, nameof Status.Draft, nameof Command.Approve)>]
let anyApproval (state: Status) seen = state <> Approved || seen

[<StateMachine(nameof apply, nameof Status.Draft, "Approve(Clerk)")>]
let requiresClerk (state: Status) seen = state <> Approved || seen

[<StateMachine(nameof apply, nameof Status.Draft, "Approve(Director)")>]
let unknownRole (state: Status) (seen: bool) = state <> Approved || seen

type Level = Junior = 0 | Senior = 1
type Review = Sign of Level | Withdraw
let review state command =
    match command with
    | Sign Level.Senior -> Approved
    | Sign level when int level = 42 -> Approved
    | Sign _ -> state
    | Withdraw -> Draft

[<StateMachine(nameof review, nameof Status.Draft, "Sign(Senior)")>]
let seniorOnly (state: Status) seen = state <> Approved || seen

type Message = Send of string | Clear
let send (state: Status) (cmd: Message) = state

[<StateMachine(nameof send, nameof Status.Draft)>]
let stringCommand (state: Status) = true

let countersign state command =
    match state, command with
    | Draft, Approve Clerk -> Pending
    | Pending, Approve Manager -> Approved
    | _ -> state

[<StateMachine(nameof countersign, nameof Status.Draft)>]
let cannotFinish (state: Status) = state <> Approved

[<StateMachine(nameof countersign, nameof Status.Draft, "Approve(Clerk)")>]
let needsFirstSignature (state: Status) seen = state <> Approved || seen

type Access = Allow of bool | Block

let grant state command =
    match command with
    | Allow true -> Approved
    | _ -> state

[<StateMachine(nameof grant, nameof Status.Draft, "Allow(true)")>]
let explicitConsent (state: Status) seen = state <> Approved || seen

type Joint = Accept of Role * bool | Decline
let joint (state: Status) (cmd: Joint) = state

[<StateMachine(nameof joint, nameof Status.Draft)>]
let multipleFields (state: Status) = true

let save (state: Command) (cmd: Access) = state

[<StateMachine(nameof save, nameof Command.Reject)>]
let payloadState (state: Command) = true

[<StateMachine(nameof broken, nameof Status.Draft)>]
let invalidEdge (before: Status) (command: Command) (after: Status) =
    match command with
    | Approve role when role = Role.Clerk -> before = after
    | _ -> true

let direct (state: Status) (cmd: Command) =
    if cmd = Approve Manager then Approved else state

[<StateMachine(nameof direct, nameof Status.Draft, "Approve(Manager)")>]
let matchWholeCommand (state: Status) seen = state <> Approved || seen

[<StateMachine(nameof direct, nameof Status.Draft)>]
let neverApproved (state: Status) = state <> Approved

// A false payload is a specific value. Only the bare case matches either value.
[<StateMachine(nameof grant, nameof Status.Draft, "Allow(false)")>]
let requiresDenial (state: Status) seen = state <> Approved || seen

[<StateMachine(nameof grant, nameof Status.Draft, nameof Access.Allow)>]
let requiresDecision (state: Status) seen = state <> Approved || seen
