# Check a workflow in C# or F#

Can a customer ship an order without ever sending a payment command? You could
test `Pay, Ship` and `Cancel, Ship`, but there is always a longer sequence that
you haven't tried. Here you write the rule once, and DotNetProve checks it
against sequences of commands of every length.

This page shows how to do that in both languages:

- [Start with an order workflow](#start-with-an-order-workflow) and
  [the three kinds of rule](#three-kinds-of-rule) you can write about it.
- [Commands with payloads](#commands-with-payloads), for rules such as "a
  manager must approve".
- [Guards and data-carrying states](#guards-and-data-carrying-states), for
  amounts and other values that the workflow stores.
- [Record states](#record-states), for a workflow that remembers several things
  at once, such as who submitted a request and who approved it.

[Checking business rules](../business-rules.md) introduces workflow checks with
one worked example. These are the words from that page that you'll meet here:

| Word | Meaning |
| --- | --- |
| State | What the workflow remembers, such as an order's status. |
| Command | Something a person or system asks for, such as `Pay`. |
| Transition | The function that takes the current state and a command and returns the next state. |
| History | A sequence of commands from the starting state, such as `[Pay, Ship]`. |
| Reachable | Some history leads to this state. |
| Invariant | A fact that is true at the start and stays true after every command. |
| Induction | How the prover covers histories of every length. It shows the rule holds at the start, then shows that no single command can break it. |

The [glossary](../concepts/index.md#words-used-in-these-docs) covers general terms
such as proof and counterexample.

## Start with an order workflow

| Current status | Command | Next status |
| --- | --- | --- |
| Pending | Pay | Paid |
| Pending | Cancel | Cancelled |
| Paid | Ship | Shipped |
| Paid | Refund | Refunded |

Other commands leave the status unchanged. For example, `Ship` does nothing to a
pending order.

The code below implements this table as a transition function named `Apply` in C#
and `apply` in F#. Three rules follow it. Each rule is a function that returns
`true` when all is well:

```csharp
enum Status { Pending, Paid, Shipped, Cancelled, Refunded, Invalid }
enum Command { Pay, Ship, Cancel, Refund, Retry }

static Status Apply(Status state, Command command) => (state, command) switch
{
    (Status.Pending, Command.Pay) => Status.Paid,
    (Status.Pending, Command.Cancel) => Status.Cancelled,
    (Status.Paid, Command.Ship) => Status.Shipped,
    (Status.Paid, Command.Refund) => Status.Refunded,
    (Status.Invalid, _) => Status.Shipped,
    _ => state
};

[StateMachine(nameof(Apply), nameof(Status.Pending), nameof(Command.Pay))]
static bool ShipmentRequiresPayment(Status state, bool paymentSeen) =>
    state != Status.Shipped || paymentSeen;

[StateMachine(nameof(Apply), nameof(Status.Pending))]
static bool OnlyPaidCanShip(Status before, Command command, Status after) =>
    after != Status.Shipped || before == Status.Shipped ||
    (before == Status.Paid && command == Command.Ship);

[StateMachine(nameof(Apply), nameof(Status.Cancelled))]
static bool CancelledStaysCancelled(Status state) => state == Status.Cancelled;
```

<div class="fs-alt"></div>

```fsharp
type Status = Pending | Paid | Shipped | Cancelled | Refunded
type Command = Pay | Ship | Cancel | Refund | Retry

let apply state command =
    match state with
    | Status.Pending ->
        match command with
        | Command.Pay -> Status.Paid
        | Command.Cancel -> Status.Cancelled
        | _ -> state
    | Status.Paid ->
        match command with
        | Command.Ship -> Status.Shipped
        | Command.Refund -> Status.Refunded
        | _ -> state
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
```

The full files are the [C#](../../tests/histories/Orders.cs) and
[F# enum](../../tests/histories-fsharp/Orders.fs) versions. The F# code above
uses [union cases](../../tests/histories-unions/Orders.fs), and the same checks
work with F# enums.

The C# example also has an `Invalid` state with a transition to `Shipped`. That
looks like a way to ship without paying. The rules still hold, because no
sequence of commands starting in `Pending` reaches `Invalid`. The prover checks
transitions from reachable states.

### Run the checks

From the root of a clone of the repository:

```sh
dotnet build tests/histories -c Release
dotnet prove tests/histories/bin/Release/net10.0/Specs.dll --only ShipmentRequiresPayment
```

`--only` picks one rule by its exact name. Look for this result:

```text
ok   ShipmentRequiresPayment (nint 64): proved (all finite histories)
```

"All finite histories" means that the rule holds after any number of commands,
in any order. The [examples page](../examples.md#order-histories) has the
commands for the F# versions, and lets you compare two versions of the same
workflow.

If you don't have the `dotnet prove` tool, or want the version that matches
your clone, you can [run the prover from source](../cli.md#run-from-source).

## Three kinds of rule

Mark a rule with the `StateMachine` attribute. It takes two or three names:

1. The transition function to check, such as `nameof(Apply)`.
2. The state to start in, such as `nameof(Status.Pending)`.
3. Optionally, one command to watch for, such as `nameof(Command.Pay)`.

The parameters of your rule decide what it can talk about:

| Spec arguments | What must hold |
| --- | --- |
| `(State state)` | The rule holds in the starting state and after every command. |
| `(State before, Command command, State after)` | Every step from a reachable state satisfies the rule, including steps that leave the state unchanged. |
| `(State state, bool seen)` | The rule holds in the starting state and after every command. The flag `seen` records whether the command named in the third attribute argument has occurred. |

The order example has one rule of each kind. In each one, read `A || B` as "if A
is false, then B must hold".

**A rule about a state.** `CancelledStaysCancelled` starts from `Cancelled` and
says that the status is still `Cancelled` after any commands.

**A rule about one step.** `OnlyPaidCanShip` looks at the state before a command,
the command and the state after it. If the order has just become `Shipped`, it
was `Paid` before and the command was `Ship`. The middle condition,
`before == Status.Shipped`, allows an order that had already shipped.

**A rule about the past.** `ShipmentRequiresPayment` says that a shipped order
has seen a `Pay` command. The status alone can't tell you that, so the rule names
`Pay` as the command to watch and receives the flag `paymentSeen`.

### What the flag remembers

The flag starts false and stays true once the command occurs, even when the
workflow ignores it. For example, `[Cancel, Pay]` leaves the status `Cancelled`
with `paymentSeen = true`.

So the flag tells you that someone sent `Pay`. It doesn't tell you that the
payment went through. To check successful payment, model an event such as
`PaymentAccepted`, or encode acceptance in the state.

### See a rule fail

The same files have a faulty transition that lets `Retry` turn a cancelled order
into a paid one:

```csharp
static Status Broken(Status state, Command command) =>
    state == Status.Cancelled && command == Command.Retry ? Status.Paid : Apply(state, command);

[StateMachine(nameof(Broken), nameof(Status.Pending), nameof(Command.Pay))]
static bool UnpaidShipment(Status state, bool paymentSeen) =>
    state != Status.Shipped || paymentSeen;
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/histories-fsharp/Orders.fs"
let broken state command =
    match state, command with
    | Status.Cancelled, Command.Retry -> Status.Paid
    | _ -> apply state command

[<StateMachine(nameof broken, nameof Status.Pending, nameof Command.Pay)>]
let unpaidShipment (state: Status) paymentSeen =
    state <> Status.Shipped || paymentSeen
```

`UnpaidShipment` is the payment rule again, applied to the faulty transition. The
prover answers with a history that breaks it:

```text
FAIL UnpaidShipment (nint 64): state invariant fails at Orders::UnpaidShipment when history = [Cancel, Retry, Ship], state = Shipped, Pay seen = false
```

Follow the commands from `Pending`: `Cancel` gives `Cancelled`, `Retry` gives
`Paid`, and `Ship` gives `Shipped`. Nobody sent `Pay`, so the flag is still false
and the rule returns `false`.

A rule about one step can miss this bug. The
[order history guide](../how-to/check-order-history.md#read-the-statemachine-arguments)
has the same faulty retry. There, `onlyPaidCanShip` passes because `Ship` starts
in `Paid`, while `shipmentRequiresPayment` fails on `[Cancel, Retry, Ship]`
because `paymentSeen` is still false.

### What a workflow check needs

The rule (the **spec**):

- is a static, non-generic method, or a function in an F# module, that returns a
  Boolean;
- is in the same type or module as the transition.

The transition:

- has the signature `State × Command → State`: it takes a state and a command and
  returns a state;
- is pure, meaning it computes a result and changes nothing else;
- is static and non-generic (it has no type parameters).

States and commands can each be any of these, and you can mix them. For example,
enum states can go with union commands, or the other way round.

- CLR enums (an ordinary C# `enum`, or an F# enum)
- F# reference unions, which are ordinary F# unions without `[<Struct>]`
- [immutable F# records](#record-states)
- C# unions
- closed C# record hierarchies, meaning a base record with a fixed set of cases

Both states and commands can [carry data](#guards-and-data-carrying-states). You
don't need an array of commands or a loop. The checker reads the compiled
transition and supplies the commands itself.

**Build F# examples in Release.** The F# repository example matches both values
together with `match state, command with`. A Debug build can retain a
`System.Tuple` local that the prover skips. The nested matches in the F# code
above work in both configurations.

## Commands with payloads

A workflow might require approval by a manager. Checking for any `Approve`
command would let a clerk's approval satisfy that rule. The rule has to look at
the command's **payload**, which is the data the command carries. Here that is
the approver's role.

This [F# approval example](../../tests/histories-payload/Orders.fs) checks the
role as well as the command. In C#, the five possible commands fit in
an enum. In F#, `Approve` carries the role as a separate value.

```csharp
enum Status { Draft, Pending, Approved, Rejected }
enum Command { SubmitInvoice, SubmitReceipt, ApproveClerk, ApproveManager, Reject }

static Status Apply(Status state, Command command) => (state, command) switch
{
    (Status.Draft, Command.SubmitInvoice) => Status.Pending,
    (Status.Pending, Command.ApproveManager) => Status.Approved,
    (Status.Pending, Command.Reject) => Status.Rejected,
    _ => state
};

[StateMachine(nameof(Apply), nameof(Status.Draft), nameof(Command.ApproveManager))]
static bool RequiresManager(Status state, bool seen) => state != Status.Approved || seen;
```

<div class="fs-alt"></div>

```fsharp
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
```

In C#, `nameof(Command.ApproveManager)` selects one enum member. In F#,
`"Approve(Manager)"` selects one case and payload. The following selectors
apply to F# union commands.

| Argument | Sets the flag on |
| --- | --- |
| `nameof Command.Approve` | Any `Approve`, including `Approve Clerk` |
| `"Approve(Manager)"` | Only `Approve Manager` |
| `"Allow(true)"` | Only `Allow true` for a Boolean command case |

Write the exact case and member names without spaces or type qualifiers. Use
lowercase `true` and `false`. An unknown selector skips the check, so the rule
stays unchecked. For example, `"Approve(Director)"` reports
`skipped: unknown or ambiguous [StateMachine] command 'Approve(Director)'`.

### Check the step as well

The flag includes ignored requests. If a manager tries to approve a draft, nothing
happens to the document, but the flag is set. To require the right role on the
actual transition to `Approved`, also check a rule about one step. The example
calls it `onlyManager`:

```csharp
[StateMachine(nameof(Apply), nameof(Status.Draft))]
static bool OnlyManager(Status before, Command command, Status after) =>
    command == Command.ApproveManager || after != Status.Approved || before == Status.Approved;
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/histories-payload/Orders.fs"
[<StateMachine(nameof apply, nameof Status.Draft)>]
let onlyManager (before: Status) (command: Command) (after: Status) =
    match command with
    | Approve Manager -> true
    | _ -> after <> Approved || before = Approved
```

It says that any command other than a manager's approval can't move a document
into `Approved`.

### See the role check catch a bug

The example also has a transition named `broken`, with a second branch that lets a
clerk approve a pending invoice:

```csharp
static Status Broken(Status state, Command command) =>
    state == Status.Pending && command == Command.ApproveClerk
        ? Status.Approved : Apply(state, command);

[StateMachine(nameof(Broken), nameof(Status.Draft), nameof(Command.ApproveManager))]
static bool Bypass(Status state, bool seen) => state != Status.Approved || seen;
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/histories-payload/Orders.fs"
let broken state command =
    match state, command with
    | Pending, Approve Clerk -> Approved
    | _ -> apply state command

[<StateMachine(nameof broken, nameof Status.Draft, "Approve(Manager)")>]
let bypass (state: Status) seen = state <> Approved || seen
```

A rule that watches for any `Approve` still passes on this code. The
role-specific check finds this history:

```text
history = [Submit(Invoice), Approve(Clerk)], state = Approved, Approve(Manager) seen = false
```

The invoice is approved, yet no manager ever sent `Approve`, so the flag is false.

Build the example from the repository root and run both rules. The spec
`requiresManager` checks `apply` and should prove. The spec `bypass` checks
`broken`. Expect exit code 1 for `bypass`.

```sh
dotnet build tests/histories-payload -c Release
dotnet prove tests/histories-payload/bin/Release/net10.0/Specs.dll --only requiresManager
dotnet prove tests/histories-payload/bin/Release/net10.0/Specs.dll --only bypass
```

## Guards and data-carrying states

A shipping rule that only checks for a previous `Pay` accepts an attempted
payment of zero. To check that the payment was accepted, give the command an
amount and a confirmation flag. Keep the accepted amount in the state.

The transition then needs a **guard**: a condition on a branch, such as
`when amount > 0`. The [C#](../../tests/histories-data-csharp/Unions.cs) and
[F#](../../tests/histories-data-fsharp/Orders.fs) examples check two rules about
it:

1. Both `Paid` and `Shipped` must carry a positive amount.
2. A pending order must accept exactly the confirmed positive payments and store
   the submitted amount.

The C# code here uses C# 15 unions. Before you run it, read
[Set up C# unions](#set-up-c-unions).

```csharp
union Status(Pending, Paid, Shipped);
sealed record Pending;
sealed record Paid(int Amount);
sealed record Shipped(int Amount);

union Command(Pay, Ship);
sealed record Pay(int Amount, bool Confirmed);
sealed record Ship;

static Status Initial() => new Pending();

static Status Apply(Status state, Command command) => (state, command) switch
{
    (Pending, Pay p) when p.Confirmed && p.Amount > 0 => new Paid(p.Amount),
    (Paid p, Ship) => new Shipped(p.Amount),
    _ => state
};

[StateMachine(nameof(Apply), nameof(Initial))]
static bool UnionPositiveAmount(Status state) => state switch
{
    Paid p => p.Amount > 0,
    Shipped s => s.Amount > 0,
    Pending => true,
    null => false
};

[StateMachine(nameof(Apply), nameof(Initial))]
static bool UnionPaymentGuard(Status before, Command command, Status after) =>
    before is not Pending || command is not Pay p ||
    (p.Confirmed && p.Amount > 0 ? after is Paid paid && paid.Amount == p.Amount : after is Pending);
```

<div class="fs-alt"></div>

```fsharp
type Status = Pending | Paid of amount:int | Shipped of amount:int | Cancelled
type Command = Pay of amount:int * confirmed:bool | Ship | Cancel | Retry

let apply state command =
    match state, command with
    | Pending, Pay (amount, true) when amount > 0 -> Paid amount
    | Pending, Cancel -> Cancelled
    | Paid amount, Ship -> Shipped amount
    | _ -> state

[<StateMachine(nameof apply, nameof Status.Pending)>]
let positiveAmount state =
    match state with
    | Paid amount | Shipped amount -> amount > 0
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
```

### Why two rules?

The first rule (`UnionPositiveAmount`, `positiveAmount`) covers `Paid` as well as
`Shipped` because `Paid` is where `Ship` gets its amount. If a paid order could
hold zero, shipping would copy the zero.

The second rule (`UnionPaymentGuard`,
`acceptsExactlyConfirmedPositivePayments`) looks at one step. Take three commands
sent to a pending order:

| Command | Required result |
| --- | --- |
| `Pay(5, true)` | `Paid(5)`. It is confirmed and positive, so it must be accepted with the same amount. |
| `Pay(0, true)` | Still `Pending`. It is confirmed, but zero isn't a positive amount. |
| `Pay(5, false)` | Still `Pending`. It isn't confirmed. |

Without the second rule, a transition that ignores every payment would pass. No
order would ever be paid, so no order could hold a bad amount.

The guard rule covers every signed `int`, including negative amounts and zero.

### Run the data examples

Both test projects include a faulty variant that accepts `>= 0`:

```csharp
static Status Broken(Status state, Command command) => (state, command) switch
{
    (Pending, Pay p) when p.Confirmed && p.Amount >= 0 => new Paid(p.Amount),
    _ => Apply(state, command)
};

[StateMachine(nameof(Broken), nameof(Initial))]
static bool UnionZeroShipment(Status state) => state is not Shipped { Amount: 0 };
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/histories-data-fsharp/Orders.fs"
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
```

The prover finds `history = [Pay(0, true), Ship], state = Shipped(0)`. In the
commands below, the last check for each project (`zeroShipment` and
`UnionZeroShipment`) deliberately exits with code 1.

```sh
dotnet build tests/histories-data-fsharp -c Release
dotnet prove tests/histories-data-fsharp/bin/Release/net10.0/Specs.dll --only positiveAmount
dotnet prove tests/histories-data-fsharp/bin/Release/net10.0/Specs.dll --only zeroShipment
dotnet build tests/histories-data-csharp -c Release
dotnet run -c Release --project src/DotNetProve -- tests/histories-data-csharp/bin/Release/net10.0/Specs.dll --only UnionPaymentGuard
dotnet run -c Release --project src/DotNetProve -- tests/histories-data-csharp/bin/Release/net10.0/Specs.dll --only UnionZeroShipment
```

The C# commands start the prover with
`dotnet run -c Release --project src/DotNetProve --` so that it comes from the
same version of the code as the example.

### Set up C# unions

- For native `union` states and commands,
  [run the prover from source](../cli.md#run-from-source) with the matching
  [annotations](../../annotations/Prove.cs). DotNetProve 0.1.11 and earlier skip
  these workflow checks.
- For a .NET 10 project, see the
  [compiler setup](../reference/objects.md#runtime-types), or use the
  [record hierarchy version](../../tests/histories-data-csharp/Orders.cs), which
  needs no `union` types.

In C#, `union` lists the cases directly, as the first line of the example does.
Two details differ from a record hierarchy:

- **A union can be empty.** `default(Command)` holds no case at all, and the
  prover tries it as a command. The transition above leaves the order unchanged
  on `default(Command)`. The `null` arm of `UnionPositiveAmount` rules out
  `default(Status)` both initially and after every command.
- **A case can be a struct.** Putting a struct case into a union boxes it, which
  means it is wrapped in an object. A boxed struct case such as `Credit(0)` still
  counts as a credit.

### Choose the starting state

The second attribute argument is a name. It can refer to either of these:

- **A case or enum member without data**, such as `nameof Status.Pending`.
- **An initializer**: a pure function with no parameters that returns the starting
  state. Use one when the starting state carries data, as in
  `let initial () = Paid 42`. The C# union example uses `Initial` to create a
  `Pending` order.

Give the initializer a name distinct from every state case or enum member. The
attribute stores only the name, so an ambiguous start leaves the check `skipped`.

To watch for every payment attempt in the C# example, pass `nameof(Pay)` as the
third argument to `StateMachine`.

### F# active patterns and Choice

You can skip this section unless your transition uses one of these F# features.

F# transitions can use complete active patterns. An active pattern is a function
that sorts a value into named cases you can match on. It is complete when every
value falls into one of those cases.

A non-null `Choice` can also be the state or command type. `Choice` is F#'s
built-in union for "one of these types". Its cases are named `Choice1Of2`,
`Choice2Of2` and so on.

- Give a choice state a pure initializer.
- To watch for a command, use an outer case name such as `"Choice1Of2"`.

The prover tracks the outer case across histories and checks the rule for
arbitrary payloads, including nested choices and immutable records. A watched
case alone says nothing about acceptance.

The [choice workflows](../../tests/histories-data-fsharp/Choices.fs) check that a
payment is positive and that the transition retains the submitted record. Another
workflow there fails when the same command object is submitted twice. The history
identifies which command was reused:

```text
history = [Choice1Of2(7), Choice1Of2(7)], command 2 reuses command 1
```

Mutable record payloads, and choices stored in fields of another union or record,
remain unresolved in these workflows.

### What data is supported

Fields use the prover's [ordinary data model](../support.md). Examples include:

- multiple fields
- integers, decimals and strings
- nested reference unions
- immutable records
- options

Reference-type states and commands are non-null, so your rule doesn't need to
handle a null order. Use explicit pattern matches for complex values. The
operations used in a guard must also be supported.

These can leave the proof unresolved, which means the rule is neither proved nor
broken:

- open hierarchies, where another assembly could add a case
- array fields
- state and command object types that overlap
- exhausted object pools, when a check needs more objects than the prover sets
  aside (see [`--object-limit`](../cli.md#options))

### How the proof covers every value

An `int` field has about four billion values, so the checker doesn't list states
one by one. For these workflows it uses induction. It checks the initial state,
then considers arbitrary field values within each reachable case and watched-flag
combination.

- A rule about a state must hold initially, and every step must preserve it.
- A rule about one step must hold for every step from the covered cases.
- The checker also verifies that every next state stays within the cases it has
  covered.

A proof covers **all finite histories**.

Considering arbitrary field values has a side effect. The prover can get stuck on
a value that no history produces, and then the result is `skipped` with a
"hypothetical predecessor". [Help a workflow proof succeed](workflow-invariants.md)
explains that message and what to do about it.

## Record states

Can the person who submitted a request approve it? The answer depends on the
requester stored by an earlier step. The
[F# request workflow](../../tests/histories-records/Orders.fs) keeps both people,
the status and a signature flag in one record:

```csharp
enum Person { Alice, Bob }
enum Status { Draft, Pending, Approved }
sealed record Request(Status Status, Person Requester, Person Approver, bool Signed);
abstract record Command;
sealed record Submit(Person Who) : Command;
sealed record Approve(Person Who) : Command;
sealed record Reset : Command;

static Request Initial() => new(Status.Draft, Person.Alice, Person.Alice, false);
static Request Apply(Request state, Command command) => (state.Status, command) switch
{
    (Status.Draft, Submit s) => new(Status.Pending, s.Who, state.Approver, state.Signed),
    (Status.Pending, Approve a) when a.Who != state.Requester =>
        new(Status.Approved, state.Requester, a.Who, true),
    (_, Reset) => Initial(),
    _ => state
};

[StateMachine(nameof(Apply), nameof(Initial))]
static bool Separation(Request state) =>
    state.Status != Status.Approved || state.Requester != state.Approver;
```

<div class="fs-alt"></div>

```fsharp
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
```

The rule `separation` says that an approved request has two different people on
it. This example proves the rule for the two declared people and every finite
history of their commands. Use the actual domain when checking a production
policy. For people, that usually means [`uint64` IDs](workflow-identities.md#symbolic-identities),
which cover every possible user.

`initial` has to put someone in both person fields, so it uses `Alice` as a
placeholder. The requester becomes meaningful on submission and the approver on
approval.

### See a self-approval

The spec `selfApproval` applies the same rule to a transition named `broken`,
which lets Alice approve a request that Alice submitted:

```csharp
static Request Broken(Request state, Command command) =>
    state.Status == Status.Pending && command is Approve { Who: Person.Alice }
        ? new(Status.Approved, state.Requester, Person.Alice, true)
        : Apply(state, command);
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/histories-records/Orders.fs"
let broken state command =
    match state.Status, command with
    | Pending, Approve Alice ->
        { state with Status = Approved; Approver = Alice; Signed = true }
    | _ -> apply state command
```

```sh
dotnet build tests/histories-records -c Release
dotnet prove tests/histories-records/bin/Release/net10.0/Specs.dll --only separation
dotnet prove tests/histories-records/bin/Release/net10.0/Specs.dll --only selfApproval
```

`separation` proves. For `selfApproval`, DotNetProve reports the following
counterexample and exits with code 1:

```text
history = [Submit(Alice), Approve(Alice)], state = { Status = Approved, Requester = Alice, Approver = Alice, Signed = true }
```

Alice submits, so `Requester` is Alice. Alice approves, and the faulty branch never
compares the two names, so `Approver` is Alice too.

### The starting record

For a record, the second attribute argument names a pure, parameterless function
in the same module. The checker verifies that the function returns one valid
starting record.

### When two records count as the same state

In this example each distinct combination of field values counts toward the
[reachable state limit](workflow-invariants.md#limits) of 256. The combination
matters because it decides what can happen next: two pending requests with
different requesters can have different next states.

Returning an unchanged record, or allocating a copy with identical fields, reaches
the same combination. A rule about one step can inspect the actual before and
after objects.

### Fields a record can have

The checker has [two methods](workflow-invariants.md#how-history-checks-work). It
either visits every reachable state, called graph exploration, or uses induction.
The fields decide which one applies:

| Record | What happens |
| --- | --- |
| An immutable F# reference record whose fields are all Booleans, [`uint64` identities](workflow-identities.md#symbolic-identities), CLR enums or fieldless F# reference unions | Graph exploration |
| Other supported fields | [Induction](#guards-and-data-carrying-states) |
| Mutable fields, struct records, or [type invariants](type-contracts.md#object-invariants) on the state | Unsupported |

A null record or a null union field fails the check.
