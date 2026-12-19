module Choices

module Local =
    type Status = Waiting | Accepted of int
    type Command = Send of int | Clear
    let (|Positive|Invalid|) x = if x > 0 then Positive x else Invalid
    let apply state command =
        match command with
        | Send (Positive x) -> Accepted x
        | Send Invalid -> state
        | Clear -> Waiting

    [<StateMachine(nameof apply, nameof Status.Waiting)>]
    let positiveOnly state =
        match state with Waiting -> true | Accepted x -> x > 0

    [<StateMachine(nameof apply, nameof Status.Waiting)>]
    let missesOne state =
        match state with Waiting -> true | Accepted x -> x <> 1

module Payments =
    type Payment = { Amount: int }
    type State = Choice<unit,Payment>
    type Command = Choice<Choice<Payment,unit>,unit>

    let initial () : State = Choice1Of2 ()
    let apply (state: State) (command: Command) : State =
        match command with
        | Choice1Of2 (Choice1Of2 p) when p.Amount > 0 -> Choice2Of2 p
        | Choice2Of2 () -> initial ()
        | _ -> state

    [<StateMachine(nameof apply, nameof initial)>]
    let positivePayment (state: State) =
        match state with Choice1Of2 () -> true | Choice2Of2 p -> p.Amount > 0

    [<StateMachine(nameof apply, nameof initial, "Choice1Of2")>]
    let paymentSeen (state: State) seen =
        match state with Choice1Of2 () -> true | Choice2Of2 _ -> seen

    [<StateMachine(nameof apply, nameof initial)>]
    let keepsRecord (before: State) (command: Command) (after: State) =
        match command, after with
        | Choice1Of2 (Choice1Of2 p), Choice2Of2 saved when p.Amount > 0 ->
            obj.ReferenceEquals(p, saved)
        | Choice1Of2 (Choice2Of2 ()), _ -> obj.ReferenceEquals(before, after)
        | _ -> true

    let broken state (command: Command) =
        match command with
        | Choice1Of2 (Choice1Of2 p) when p.Amount = 0 -> Choice2Of2 p
        | _ -> apply state command

    [<StateMachine(nameof broken, nameof initial)>]
    let acceptsZero (state: State) = positivePayment state

module Repeated =
    type Message = Choice<int,unit>
    let initial () : Message = Choice2Of2 ()
    let keep (_: Message) (cmd: Message) = cmd

    [<StateMachine(nameof keep, nameof initial)>]
    let sameCommand (_: Message) (cmd: Message) (after: Message) =
        obj.ReferenceEquals(cmd, after)

    [<StateMachine(nameof keep, nameof initial)>]
    let cannotRepeat (before: Message) (cmd: Message) (_: Message) =
        match before, cmd with
        | Choice1Of2 7, Choice1Of2 7 -> not (obj.ReferenceEquals(before, cmd))
        | _ -> true

module Boundaries =
    type State = Choice<string,unit>
    type Action = Start | Stop
    let initial () : State = Choice2Of2 ()
    let apply (state: State) action : State =
        match action with Start -> Choice1Of2 "started" | Stop -> state

    [<StateMachine(nameof apply, nameof initial)>]
    let safeText (state: State) =
        match state with Choice1Of2 s -> s.Length > 0 | Choice2Of2 () -> true

    [<StateMachine(nameof apply, nameof initial)>]
    let alreadyStarted (state: State) =
        match state with Choice1Of2 _ -> true | Choice2Of2 () -> false

    let invalid (state: State) action : State =
        match action with
        | Start -> Choice1Of2 Unchecked.defaultof<string>
        | Stop -> state

    [<StateMachine(nameof invalid, nameof initial)>]
    let invalidPayload (state: State) =
        match state with Choice1Of2 text -> not (isNull text) | Choice2Of2 () -> true

    type Nested = Choice<Choice<int,int>,unit>
    let startNested () : Nested = Choice2Of2 ()
    let invalidNested (state: Nested) action : Nested =
        match action with
        | Start -> Choice1Of2 Unchecked.defaultof<Choice<int,int>>
        | Stop -> state

    [<StateMachine(nameof invalidNested, nameof startNested)>]
    let nullInnerChoice (_: Nested) = true

    type Mutable = { mutable Total: int }
    let change (_: Action) (command: Choice<Mutable,unit>) =
        match command with Choice1Of2 _ -> Start | Choice2Of2 () -> Stop

    [<StateMachine(nameof change, nameof Action.Stop)>]
    let mutableCommand (_: Action) = true

    type Wrapped = Submit of Choice<int,unit> | Reset
    let wrapped (_: Action) cmd =
        match cmd with Submit (Choice1Of2 _) -> Start | _ -> Stop

    [<StateMachine(nameof wrapped, nameof Action.Stop)>]
    let wrappedCommand (_: Action) = true

module SharedInner =
    type Message = Choice<Choice<int,unit>,unit>
    let initial () : Message = Choice2Of2 ()
    let keep (_: Message) (cmd: Message) = cmd

    [<StateMachine(nameof keep, nameof initial)>]
    let independentMessages (before: Message) (cmd: Message) (_: Message) =
        match before, cmd with
        | Choice1Of2 (Choice1Of2 32 as a), Choice1Of2 b ->
            obj.ReferenceEquals(before, cmd) || not (obj.ReferenceEquals(a, b))
        | _ -> true

module Construction =
    [<Struct>]
    type Code =
        val Value: int
        new (_: int) = { Value = 1 }

    [<Struct>]
    type Payment = { Code: Code }

    type State = Empty | Received of int
    let apply state (command: Choice<Payment,unit>) =
        match command with
        | Choice1Of2 p -> Received p.Code.Value
        | Choice2Of2 () -> state

    [<StateMachine(nameof apply, nameof State.Empty)>]
    let impossibleCode state = state <> Received 9

    [<StateMachine(nameof apply, nameof State.Empty)>]
    let missesDefault state = state <> Received 0

    [<StateMachine(nameof apply, nameof State.Empty)>]
    let missesConstructed state = state <> Received 1

    let nested state (command: Choice<Choice<Payment,unit>,unit>) =
        match command with
        | Choice1Of2 (Choice1Of2 p) -> Received p.Code.Value
        | _ -> state

    [<StateMachine(nameof nested, nameof State.Empty)>]
    let impossibleNestedCode state = state <> Received 9

module Flags =
    [<Struct>]
    type Payload = { Amount: int; Flag: bool }

    type State = Ready | Broken
    let apply state (command: Choice<Payload,unit>) =
        match command with
        | Choice1Of2 p when p.Flag && p.Flag <> true -> Broken
        | _ -> state

    [<StateMachine(nameof apply, nameof State.Ready)>]
    let validFlag state = state = Ready
