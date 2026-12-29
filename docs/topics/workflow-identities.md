# Check who did what in a workflow

An expense is submitted, rejected and reopened. Can the person who submitted it
now approve it? Can a retry swap the owner of an account, or lose track of the
money already paid? The status alone doesn't answer these questions. The workflow
has to remember who acted and what they sent, and your rules have to compare those
values.

Pick the section that matches your question:

| Question | Section |
| --- | --- |
| Can someone approve their own request? | [Symbolic identities](#symbolic-identities) |
| Does a retry keep the owner, the transaction ID and the balance? | [Identity, retries and balances](#identity-retries-and-balances) |
| Can a repeated command save an event twice? | [Retries and persisted events](#retries-and-persisted-events) |
| My command's constructor only allows valid values. Does the prover know? | [Constructor guarantees and command histories](#constructor-guarantees-and-command-histories) |
| How do I replay a history that says `reuses command 1` or shows `#1`? | [Reading a history with objects](#reading-a-history-with-objects) |
| Can I check an array of commands with an ordinary `[Prove]` spec? | [Proving a fold over an array of commands](#proving-a-fold-over-an-array-of-commands) |

The page assumes that you have written a `StateMachine` rule before. If you
haven't, start with [Checking business rules](../business-rules.md) or the
[guide in C# and F#](state-machines.md). They explain the words state, command,
transition, history, invariant and induction.

## Symbolic identities

An expense can be submitted by any user. Even after a rejection and reopening, the
original requester must not approve it.

Testing this with two or three made-up users leaves all the others unchecked.
Use `ulong` in C# or `uint64` in F# for both the record fields and the IDs
that commands carry. The F# example calls this type `UserId`.

Each command can then carry any of the 2⁶⁴ possible values, including zero and
`UInt64.MaxValue`. Each step can reuse an earlier ID or introduce a new one. The
prover treats an ID as a **symbolic** value: one that stands for every possible
number at once.

```csharp
static class Expenses
{
    enum Status { Draft, Pending, Rejected, Approved }
    sealed record Expense(Status Status, ulong Requester, ulong Approver);
    abstract record Command;
    sealed record Submit(ulong Who) : Command;
    sealed record Reject(ulong Who) : Command;
    sealed record Reopen(ulong Who) : Command;
    sealed record Approve(ulong Who) : Command;

    static Expense initial() => new(Status.Draft, 0, 0);

    static Expense apply(Expense state, Command command) =>
        (state.Status, command) switch
        {
            (Status.Draft, Submit s) => new(Status.Pending, s.Who, 0),
            (Status.Pending, Reject r) when r.Who != state.Requester =>
                new(Status.Rejected, state.Requester, 0),
            (Status.Rejected, Reopen) => new(Status.Pending, state.Requester, 0),
            (Status.Pending, Approve a) when a.Who != state.Requester =>
                new(Status.Approved, state.Requester, a.Who),
            _ => state
        };

    [StateMachine(nameof(apply), nameof(initial))]
    static bool separation(Expense state) =>
        state.Status != Status.Approved || state.Requester != state.Approver;

    [StateMachine(nameof(apply), nameof(initial))]
    static bool preservesRequester(Expense before, Command cmd, Expense after) =>
        before.Status == Status.Draft || before.Requester == after.Requester;
}
```

<div class="fs-alt"></div>

```fsharp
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

[<StateMachine(nameof apply, nameof initial)>]
let preservesRequester (before: Expense) (cmd: Command) (after: Expense) =
    before.Status = Draft || before.Requester = after.Requester
```

### Why there are two rules

`separation` compares the requester and approver IDs stored on an approved
expense. That leaves a gap. If reopening replaced the requester ID, the original
requester could approve the expense and still pass that check, because the two
stored IDs would differ.

`preservesRequester` closes the gap. It checks that the ID stays fixed after
submission.

`initial` has to put some number in the ID fields, so a draft starts with zero.
Zero there is a placeholder. It remains a legal user ID, so a user whose ID is zero
is covered too.

### Run the expense example

The [expense example](../../tests/histories-identities/Orders.fs) also includes a
faulty transition named `broken`. Its `Tracked` record adds two fields,
`Reopened` and `Reviewer`. Look at the approval branch. Once someone reopens
the expense, it checks the approver against that person instead of the requester.

```csharp
(Status.Pending, Approve a)
    when a.Who != (state.Reopened ? state.Reviewer : state.Requester) =>
    new(Status.Approved, state.Requester, a.Who, state.Reviewer, state.Reopened),
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/histories-identities/Orders.fs"
| Pending, Approve who when who <> (if state.Reopened then state.Reviewer else state.Requester) ->
    { state with Status = Approved; Approver = who }
```

Run the F# project from the repository root to compare the two transitions.
The first two checks use `apply`. The last checks `broken` for self-approval.

```sh
dotnet build tests/histories-identities -c Release
dotnet prove tests/histories-identities/bin/Release/net10.0/Specs.dll --only separation
dotnet prove tests/histories-identities/bin/Release/net10.0/Specs.dll --only preservesRequester
dotnet prove tests/histories-identities/bin/Release/net10.0/Specs.dll --only selfApproval
```

The first two report `proved (all finite histories)`. The third fails with this
history:

```text
history = [Submit(UserA), Reject(UserB), Reopen(UserC), Approve(UserA)]
```

User A submits, B rejects and C reopens. `broken` now compares the approver with C,
so A can approve.

### Comparing identities

`UserA`, `UserB` and `UserC` are labels. A label has the same numeric ID throughout
one F# report. The C# example prints numeric IDs directly. The F# report also
includes the actual IDs, so you can run the commands again.
Yours may differ from these:

```text
IDs [UserA = 18446744073709551615, UserB = 18446744065119617023, UserC = 0]
```

The [test replay](../../tests/histories-identities/Replay.fsx) runs such a history
against both implementations.

#### How the prover covers every ID

You can skip this part unless a check on IDs stays unresolved.

The C# record hierarchy above uses
[induction](workflow-invariants.md#induction-and-the-search-for-a-failure).
For the F# expense model, the checker groups records by their other
field values and by which ID fields are equal. For example, one group is "approved,
with requester and approver different". It keeps a concrete history for each group.

Before returning a proof, it asks Z3, the solver, whether **any** record in those
groups can violate a check or reach a next state outside the groups. Discovery,
which [suggests rules](discover-contracts.md#discovering-business-invariants), also
checks that all transitions are covered for each source group and command category.

Sometimes one particular value matters, such as a special account number. The
checker can then distinguish additional IDs and repeat the search. Each repeat is
called a refinement. The example file has such a case, a transition that lets one
user approve their own expense:

```csharp
static Expense special(Expense state, Command command) =>
    (state.Status, command) switch
    {
        (Status.Pending, Approve a)
            when a.Who == 9223372036854775825UL && a.Who == state.Requester =>
            new(Status.Approved, state.Requester, a.Who),
        _ => apply(state, command)
    };
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/histories-identities/Orders.fs"
let special (state: Expense) command =
    match state.Status, command with
    | Pending, Approve who when who = 9223372036854775825UL && who = state.Requester ->
        { state with Status = Approved; Approver = who }
    | _ -> apply state command
```

The F# rule `rareBypass` checks it and fails with
`history = [Submit(UserA), Approve(UserA)]`, where `UserA = 9223372036854775825`.

A possible failure in an unreachable record never counts as a counterexample.

#### Limits for identities

- The F# grouping algorithm handles up to 256 groups. A group with the
  [watched-command flag](state-machines.md#what-the-flag-remembers) on and the same
  group with it off count as two.
- If four refinements are insufficient, or Z3 can't finish, the proof stays
  unresolved, and discovery withholds the workflow facts.
- These are outside this model: watching for a command with an exact numeric ID,
  `Guid` fields, and single-case unions that wrap a `uint64`.

To track any `Approve`, use the command case name as the third `StateMachine`
argument. To check who acted, compare IDs in the rule, as `separation` does.

## Identity, retries and balances

Two rules that sound similar can fail independently:

- An owner and an approver must be different people.
- A retry must keep the original owner.

Swapping the two people satisfies the first rule and breaks the second. The spec
below checks both rules, along with the transaction ID. In this workflow a retry
rebuilds the account record, and it takes the transaction ID from the stored
receipt.

```csharp
closed record State;
sealed record Empty : State;
sealed record Active(ulong OwnerId, ulong ApproverId, ulong TransactionId, ulong ReceiptId) : State;
closed record Command;
sealed record Start(ulong OwnerId, ulong ApproverId, ulong TransactionId) : Command;
sealed record Retry : Command;
static State Initial() => new Empty();
static State Apply(State state, Command command) => (state, command) switch
{
    (Empty, Start s) when s.OwnerId != s.ApproverId =>
        new Active(s.OwnerId, s.ApproverId, s.TransactionId, s.TransactionId),
    (Active a, Retry) => new Active(a.OwnerId, a.ApproverId, a.ReceiptId, a.TransactionId),
    _ => state
};

[StateMachine(nameof(Apply), nameof(Initial))]
static bool KeepsIdentity(State before, Command command, State after) =>
    before is not Active a || after is Active b && a.OwnerId == b.OwnerId &&
    a.TransactionId == b.TransactionId && b.OwnerId != b.ApproverId;
```

<div class="fs-alt"></div>

```fsharp
type State =
    | Empty
    | Active of ownerId:uint64 * approverId:uint64 * transactionId:uint64 * receiptId:uint64
type Command = Start of uint64 * uint64 * uint64 | Retry

let apply state command =
    match state, command with
    | Empty, Start (owner, approver, id) when owner <> approver ->
        Active (owner, approver, id, id)
    | Active (owner, approver, id, receipt), Retry ->
        Active (owner, approver, receipt, id)
    | _ -> state

[<StateMachine(nameof apply, nameof State.Empty)>]
let keepsIdentity before (_: Command) after =
    match before, after with
    | Empty, _ -> true
    | Active (owner, _, id, _), Active (next, approver, nextId, _) ->
        owner = next && id = nextId && next <> approver
    | _ -> false
```

This rule passes only if the receipt always holds the same number as the
transaction ID. Nobody wrote that fact down. In the
[C# account workflow](../../tests/histories-data-csharp/Orders.cs), the checker
infers and proves it, together with the fact that the two people differ:

```text
ok   KeepsIdentity (nint 64): proved (all finite histories) (inferred and proved Active.OwnerId != Active.ApproverId, Active.TransactionId = Active.ReceiptId)
```

### A retry that swaps the owner

The C# file also has a faulty transition that swaps the two people for one
particular account:

```csharp
static State Broken(State state, Command command) => (state, command) switch
{
    (Active { OwnerId: 1, ApproverId: 2, TransactionId: 3 }, Retry) => new Active(2, 1, 3, 3),
    _ => Apply(state, command)
};
```

<div class="fs-alt"></div>

```fsharp no-check reason="Extends the account workflow above"
let broken state command =
    match state, command with
    | Active (1UL, 2UL, 3UL, _), Retry -> Active (2UL, 1UL, 3UL, 3UL)
    | _ -> apply state command
```

On this transition `StillDistinct`, which checks only that the two people differ,
proves. `ReplacedOwner`, which is the full rule, fails after
`[Start(1, 2, 3), Retry]`:

```text
state = Active(1, 2, 3, 3) -> Active(2, 1, 3, 3)
```

The owner changed from 1 to 2, although the owner and approver are still two
different people.

### Which values can be compared

The prover's own equality and inequality facts cover:

- integer values
- Booleans
- CLR enums of the same type
- fieldless F# unions with one shared object per case (a singleton) and standard
  equality
- strings, compared by ordinal contents (character by character), with nulls
  accounted for
- framework GUIDs, compared on all 128 bits

The [F# payment workflow](../../tests/histories-data-fsharp/Orders.fs) uses these to
check the order ID, code and currency against the nested payment record.

This support covers comparing values. Other operations, such as generating a fresh
GUID, can still leave a proof unresolved.

### See which values survive an update

Run the CLI with `--infer` on a proved workflow whose states carry data. The result
then lists the fields that commands leave unchanged. For example, the F# rule
`sameOrder` reports:

```text
Retry preserves Paid.orderId, Paid.code, Paid.currency, Paid.payment.OrderId, Paid.payment.Code, Paid.payment.Currency
```

Only `Retry` is listed, because a new `Pay` can replace the order. For
`KeepsIdentity`, every command keeps the fields, and the line starts with
`all commands preserve`.

How the analysis works:

- It checks the same field on the state after the command whenever the state before
  has that field. Moving to a state that drops the field also breaks preservation.
- It first tries every command together, then individual named commands for the
  remaining fields.
- It considers up to 24 source fields, and eight named commands for the individual
  checks.
- A missing result leaves preservation open. It doesn't mean that the field
  changes. For a guarantee you depend on, write an explicit rule about one step.

Run the examples. `--widths 32,64` repeats each check for 32-bit and 64-bit
processes. Expect `sameOrder` and `KeepsIdentity` to prove, and `ReplacedOwner` to
fail.

```sh
dotnet build tests/histories-data-fsharp -c Release
dotnet build tests/histories-data-csharp -c Release
dotnet prove tests/histories-data-fsharp/bin/Release/net10.0/Specs.dll --only sameOrder --infer --widths 32,64
dotnet prove tests/histories-data-csharp/bin/Release/net10.0/Specs.dll --only KeepsIdentity --infer --widths 32,64
dotnet prove tests/histories-data-csharp/bin/Release/net10.0/Specs.dll --only ReplacedOwner --widths 32,64
```

### Balances that must add up

A partly paid invoice stores a total, the amount paid and the amount remaining. Do
they always add up?

```csharp
closed record State;
sealed record Open : State;
sealed record Partial(int Total, int Paid, int Remaining) : State;
closed record Command;
sealed record Charge(int Total, int Paid) : Command;
sealed record Retry : Command;
static State Initial() => new Open();
static State Apply(State state, Command command) => command switch
{
    Charge c when c.Paid >= 0 && c.Paid <= c.Total => new Partial(c.Total, c.Paid, c.Total - c.Paid),
    _ => state
};

[StateMachine(nameof(Apply), nameof(Initial))]
static bool Balanced(State before, Command command, State after) =>
    before is not Partial p || (long)p.Paid + p.Remaining == p.Total;
```

<div class="fs-alt"></div>

```fsharp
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
```

For balances, the checker tries equations of the form `total = paid + remaining` on
three distinct integer fields in the same case. This also expresses
`remaining = total - paid`. Here it finds the equation it needs, and `Balanced`
reports `inferred and proved Partial.Total = Partial.Paid + Partial.Remaining`.

In the F# example, `wrongChange` checks a faulty transition that stores a remainder
of 7 for a total of 10 with 4 paid. The remainder should be 6, so the rule fails
after `[Charge(10, 4), Retry]`.

#### Watch for wrapped arithmetic

An `int` that goes past its smallest or largest value wraps around to the other end.
Subtracting 1 from `int.MinValue` produces `int.MaxValue`. That is why the rules
above convert to `long` or `int64` before adding or subtracting. This is called
widening.

- **In your rule**, widen the operands when you check a mathematical total.
- **In its own equations**, the prover widens the values before adding them, so a
  wrapped result can't establish the mathematical equation.
- **In the code under test**, arithmetic keeps its ordinary .NET behavior.

The C# rule `Wrapped` fails on this case. Its transition accepts a total of
`int.MinValue` with 1 paid, and stores `int.MaxValue` as the remainder. Added as
`long`, the two parts give 2147483648, which isn't the total. Added as `int`, they
would wrap back to `int.MinValue` and look correct.

## Retries and persisted events

A document receives a second completion command after it is published. The code
might return the previous result, which is fine. It might also ask for the
completion event to be written to the journal (the store of saved events) a second
time. Both leave the document at `Published`, so a rule about the final state passes
in both cases.

The [flag for a watched command](state-machines.md#what-the-flag-remembers) doesn't
help either. It also records attempts that the code rejected.

To detect the extra write, record the decision itself. The
[FCQRS experiment](../../experiments/fcqrs/README.md), which checks an event-sourced
document workflow, does this in `after.WroteCompletion`. It decides the value on
**each** step: true only for a request to persist a completion, and false for every
other outcome. The experiment generates the F# rule. The C# version uses a
`Phase` enum for the same two waiting states.

```csharp
[StateMachine(nameof(observe), nameof(start))]
static bool completionOnlyWhileWaiting(Snapshot before, Command cmd, Snapshot after) =>
    !after.WroteCompletion || before.Phase == Phase.WaitingA || before.Phase == Phase.WaitingB;
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from the model printed by experiments/fcqrs/Extract.fsx"
[<StateMachine(nameof observe, nameof start)>]
let completionOnlyWhileWaiting (before: Snapshot) (_cmd: Command) (after: Snapshot) =
    not after.WroteCompletion || before.Phase = WaitingA || before.Phase = WaitingB
```

In C#, test for both waiting phases explicitly when deciding to write. An enum
can hold an unnamed value, so excluding only `Published` leaves a gap.

The rule requires the **previous** phase to be waiting whenever the flag is true. On
the second completion the previous phase is already published, so an extra write
breaks the rule.

The two waiting phases are for two different slugs, the short names that identify a
published document. Checking that the slug matches needs a separate rule.

### What the experiment proves

This technique uses an ordinary record state and an explicit observation. The
experiment extracts a finite table by running the sample on selected inputs. A proof
of that table covers every finite history over those commands. It leaves other inputs
and the behavior of the actual journal open.

## Constructor guarantees and command histories

Suppose a command's constructor replaces every number below 1 with 1. Can your rule
rely on the stored value being positive? Often it can. The
[C# construction examples](../../tests/histories-data-csharp/Orders.cs) include this
sealed record, whose `Value` can't be set after construction. The F# version
keeps the raw input and applies the same lower bound whenever it reads `Value`.

```csharp
sealed record State(int Value);
sealed record Set
{
    public int Value { get; }
    public Set(int x) => Value = x < 1 ? 1 : x;
}

static State Initial() => new(1);
static State Apply(State s, Set command) => new(command.Value);

[StateMachine(nameof(Apply), nameof(Initial))]
static bool Positive(State state) => state.Value > 0;
```

<div class="fs-alt"></div>

```fsharp
type State = { Value: int }
type Set =
    { Input: int }
    member cmd.Value = if cmd.Input < 1 then 1 else cmd.Input

let initial () = { Value = 1 }
let apply (_: State) (command: Set) = { Value = command.Value }

[<StateMachine(nameof apply, nameof initial)>]
let positive (state: State) = state.Value > 0
```

Both versions check positivity for every finite history, including commands
with zero or negative inputs. Only the C# version relies on a constructor
guarantee.

### When the guarantee holds

The prover covers histories of every length by induction: it shows that no single
command can break the rule, whatever values the command carries. For sealed records
with readonly scalar fields (single values such as numbers), induction can use the values produced by all supported constructors, including
private ones. The prover also checks two things:

- The object can't escape during initialization, meaning that no other code gets
  hold of it before the constructor finishes.
- A copy preserves the original values. The prover relies on this only after checking
  that the compiled code copies every field unchanged.

### What defeats it

- **An alternate constructor** that stores zero.
- **An `init` setter**, which can replace a value after construction.

The rule `InitBypass` shows the second case. Its command clamps the value in the
constructor and also has an `init` setter. In F#, copying a public record
can bypass the same check in a factory function.

```csharp
sealed record Editable
{
    public int Value { get; init; }
    public Editable(int x) => Value = x < 1 ? 1 : x;
}
```

<div class="fs-alt"></div>

```fsharp
type Editable = { Value: int }

let create x = { Value = if x < 1 then 1 else x }
let bypass = { (create 1) with Value = 0 }
```

The C# rule fails with `history = [Editable(0)]`. Read the arguments in a history as stored
field values. `new Editable(0)` would store 1, so to replay this history, write
`new Editable(1) { Value = 0 }`.

### When the check is skipped

If induction fails, the prover
[searches for a real history](workflow-invariants.md#induction-and-the-search-for-a-failure).
That search must find a way to construct each command with the values it shows. It can't use a
restriction on the search as an assumption in the proof.

A custom copy constructor or a private factory can therefore leave a check `skipped`,
if the search can't validate how to construct the command. The message is
`could not validate every construction path for ...`, followed by the type.

### Structs

For a struct payload, `default(T)` is possible even if every constructor sets a field
to a positive value. So a field that your constructors never set to zero can still be
zero.

The history search also checks the values produced by supported struct constructors.
If induction admits a negative value but the search can't construct it, the rule stays
open.

### Options, Results and Choices

For an F# option, `Result` or `Choice`, only the active case supplies a payload.

The [Choice construction example](../../tests/histories-data-fsharp/Choices.fs) wraps
a struct inside a payment record. Its constructor stores 1 even when called with 9,
and the default struct stores 0:

```csharp
readonly struct Code
{
    public readonly int Value;
    public Code(int _) => Value = 1;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/histories-data-fsharp/Choices.fs"
[<Struct>]
type Code =
    val Value: int
    new (_: int) = { Value = 1 }
```

The search can report either stored value. The rule excluding 9 stays open when
induction admits 9 and the search finds no way to construct it.

### Computed strings

A transition can store a string that it builds, such as `"p" + command.X`. The prover
keeps the contents only up to a length:

| Length of the result | What the prover preserves |
| --- | --- |
| Constant | Up to 64 UTF-16 code units (.NET `char` values) |
| Symbolic, meaning it depends on the input | Up to 16 code units, and the prover must prove that the code path to the store limits the value to that length |
| Longer or unbounded | Nothing. The check is `skipped`. |

In practice, check the input's length before you store the result.

### Reading a history with objects

A retry can submit the same object twice, and a rule can depend on that. Histories
therefore say when two objects are the same one. Objects nested inside a command have
identity labels such as `#1`:

| In the report | How to replay it |
| --- | --- |
| `command 2 reuses command 1` | Submit the original instance again. |
| `Cmd(Child(1)#1, Child(1)#1)` | The labels match, so pass the same child twice. |
| `Cmd(Child(1)#1, Child(1)#2)` | The labels differ, so create two children with equal values. |
| `prior state = ...` | The transition threw an exception. This is the state before that command. There is no next state to replay. |

## Proving a fold over an array of commands

`StateMachine` supplies the commands for you. If your code already takes a whole array
of commands, you can write an ordinary `[Prove]` spec about it.

The question is the same as before: can an order ship without a payment? Start with a
pure function that takes the current status and one command. The
[C# example](../../tests/csharp/OrderStates.cs) and
[F# example](../../tests/fsharp/OrderStates.fs) use these rules:

| Current status | Command | Next status |
| --- | --- | --- |
| Pending | Pay | Paid |
| Pending | Cancel | Cancelled |
| Paid | Ship | Shipped |
| Paid | Refund | Refunded |

Every other combination leaves the status unchanged.

A single call can establish that only a paid order can enter `Shipped`. To check a
whole history, **fold** the same function over the commands: start with a status, apply
the first command, then apply the next one to the result, until none are left. That is
`Aggregate` in C# and `Array.fold` in F#. The starting value is called the seed, and the
function applied at each step is the folder.

For instance, can any sequence of commands revive a cancelled order?

```csharp
[Prove]
static bool CancelledStaysCancelled(Command[] commands)
{
    return commands.Aggregate(Status.Cancelled, Apply) == Status.Cancelled;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the transition and enums in tests/fsharp/OrderStates.fs"
[<Prove>]
let cancelledStaysCancelled (commands: Command[]) =
    Array.fold apply Status.Cancelled commands = Status.Cancelled
```

Both proofs cover arbitrary lengths, including an empty history.

The linked C# file is compiled without nullable checking, so its specs also start with
`Prove.Assume(commands != null)`. See
[nullable annotations](../reference/types-and-nullability.md#nullable-annotations).

### Restrict the input

The list examples in the same files use `All` or `List.forall` to exclude `Pay` from the
input. Starting at `Pending`, the only possible final states are then `Pending` and
`Cancelled`. So without a payment, nothing ships.

### Or remember the payment

To check the payment rule **without restricting the input**, carry a flag alongside the
status. Start with `PaymentSeen` false and set it on every `Pay` command.

```csharp
public readonly record struct History(Status State, bool PaymentSeen);

[Prove]
static bool ShipmentRequiresPayment(Command[] commands)
{
    var result = commands.Aggregate(new History(Status.Pending, false), (h, c) =>
        new History(Apply(h.State, c), h.PaymentSeen || c == Command.Pay));
    return result.State != Status.Shipped || result.PaymentSeen;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the transition and enums in tests/fsharp/OrderStates.fs"
type History = { State: Status; PaymentSeen: bool }

[<Prove>]
let shipmentRequiresPayment (commands: Command[]) =
    let result =
        commands |> Array.fold (fun h c ->
            { State = apply h.State c; PaymentSeen = h.PaymentSeen || c = Command.Pay }
        ) { State = Status.Pending; PaymentSeen = false }
    result.State <> Status.Shipped || result.PaymentSeen
```

The prover works out which combinations of state and flag can be ruled out at the seed
and after each step. Here both `Paid` and `Shipped` require `PaymentSeen`, and that is
enough to prove the rule.

If the update forgets to set the flag, the proof becomes inconclusive. `ForgotPayment` in
the same C# file shows this. It is marked as an expected failure, so its line starts with
`ok`:

```text
ok   ForgotPayment (nint 64): skipped, as it must: fold invariant inconclusive: returns false at OrderStates::ForgotPayment
```

The rule gives no guarantee that an order eventually ships. For example, `[Pay, Ship]`
ends at `Shipped`, while `[Ship, Pay]` ends at `Paid`.

### What a fold proof needs

- Use CLR enums in both languages.
- Use a read-only folder: it computes the next value and changes nothing else.
- The transition can be a static function of two enums that returns the state enum.

An invariant here is a fact that is true at the seed and stays true after every step. The
prover considers the declared enum values as candidates and checks each invariant by
induction. An unnamed value such as `(Status)99` can still be a seed or a result.

If the surviving invariants are too weak, the prover reports an inconclusive fold. A
short concrete history can give a replayable counterexample. To try one, write a spec
that folds over a fixed list, such as `Ship` followed by `Pay`.
