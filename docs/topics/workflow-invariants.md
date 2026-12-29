# Help a workflow proof succeed

Did your check end with a line like this one?

```text
FAIL needsParity (nint 64): skipped: workflow induction inconclusive, hypothetical predecessor Stored(3), no counterexample through 6 commands. Try a checked [Invariant] on the state
```

The prover hasn't found a bug, and it hasn't proved your rule either. It got stuck
on a state, `Stored(3)`, that may never occur in your workflow. You can often help
by stating one more fact about the state.

This page covers:

- [What that message means](#what-a-hypothetical-predecessor-means) and how to
  decide what to do.
- [Supplying a fact yourself](#strengthening-a-workflow-with-a-checked-invariant)
  with the `Invariant` attribute.
- The facts the prover finds without your help:
  [limits on numbers](#automatic-bounds-for-workflow-states) and
  [comparisons between fields](#comparing-fields-and-nested-payloads).
- [How history checks work](#how-history-checks-work), with the
  [limits](#limits) and what other messages mean.

If you haven't checked a workflow before, start with
[Checking business rules](../business-rules.md) or the
[guide in C# and F#](state-machines.md). They explain the words state, command,
transition and history.

## What a hypothetical predecessor means

The message above comes from a small
[F# storage workflow](../../tests/histories-data-fsharp/Orders.fs). It starts
`Empty`, and a `Save` command stores a number, but only an even one:

```csharp
closed record Status;
sealed record Empty : Status;
sealed record Stored(int Value) : Status;
sealed record Released : Status;

closed record Command;
sealed record Save(int Value) : Command;
sealed record Release(int Key) : Command;
sealed record Retry : Command;

static Status Initial() => new Empty();

static Status SaveEven(Status state, Command command) =>
    command is Save s && s.Value % 2 == 0 ? new Stored(s.Value) : state;

[StateMachine(nameof(SaveEven), nameof(Initial))]
static bool needsParity(Status before, Command command, Status after) =>
    before is not Stored { Value: 3 };
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/histories-data-fsharp/Orders.fs"
type Status = Empty | Stored of int | Released
type Command = Save of int | Release of int | Retry

let saveEven state command =
    match command with
    | Save value when value % 2 = 0 -> Stored value
    | _ -> state

[<StateMachine(nameof saveEven, nameof Status.Empty)>]
let needsParity before (_: Command) (_: Status) =
    match before with
    | Stored 3 -> false
    | _ -> true
```

The rule `needsParity` says that the stored number is never 3. You can see that
this is true: 3 is odd, and `saveEven` ignores odd numbers. Why can't the prover?

It uses **induction** to cover histories of every length. Induction has two parts:

1. Show that the rule holds at the start.
2. Take any state, apply any single command, and show that the rule still holds.

The trouble is in part 2. The prover doesn't have a list of the states your
workflow can really reach. It considers every value that fits the type, and
`Stored 3` fits `Stored of int`. For that state the rule returns `false`, so the
argument has a gap.

The state before a command is called the **predecessor**. `Stored 3` is a
*hypothetical* predecessor, because no history has been found that reaches it.
Whether one exists is still an open question.

Here is the message again, piece by piece:

| Part of the message | Meaning |
| --- | --- |
| `skipped` | The rule is neither proved nor broken. The question is open. |
| `workflow induction inconclusive` | The two-part argument above has a gap. |
| `hypothetical predecessor Stored(3)` | The gap appears when the state before the command is `Stored(3)`. The prover doesn't know whether that state can occur. |
| `no counterexample through 6 commands` | The prover then tried real histories from the starting state, up to six commands long. None of them broke the rule. |
| `Try a checked [Invariant] on the state` | A fact that rules out `Stored(3)` would close the gap. |

### Decide what to do

Look at the state in the message and ask whether your workflow could ever get
there.

**It can't.** Work out why, and write the reason as a fact about the state. For
`Stored(3)` the reason is "stored numbers are always even".
[Supply that fact](#strengthening-a-workflow-with-a-checked-invariant) as an
invariant.

**It can, or you aren't sure.** You may have a real bug that takes more than six
commands to reach. Look for a longer history that leads to the state in the
message, then check what the next command does.

### A bug just out of reach

The [search depth example](../../tests/histories-data-fsharp/Orders.fs) shows why
you shouldn't treat `skipped` as "probably fine". This workflow counts up to six
and then fails:

```csharp
closed record State;
sealed record Count(int Value) : State;
sealed record Failed : State;
closed record Command;
sealed record Advance : Command;
sealed record Finish : Command;

static State initial() => new Count(0);
static State next() => new Count(1);

static State apply(State state, Command command) => (state, command) switch
{
    (Count { Value: 6 }, Finish) => new Failed(),
    (Count c, Advance) => new Count(c.Value + 1),
    _ => state
};

[StateMachine(nameof(apply), nameof(initial), nameof(Advance))]
static bool beyondSearch(State state, bool seen) => state is not Failed || !seen;
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/histories-data-fsharp/Orders.fs"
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
```

Starting at `Count 0`, six advances and one `Finish` reach `Failed`. That is seven
commands, one more than the search tries. The F# report names `Count(6)` as a
hypothetical predecessor. The C# report can instead name `Failed` with
`Advance seen = false`. Neither report gives a history that breaks the rule.

Change `initial` to `next` in the `StateMachine` attribute to start at `Count 1`.
The same failure now takes six commands, and the prover shows the full history.

```text
history = [Advance, Advance, Advance, Advance, Advance, Finish], state = Failed, Advance seen = true
```

A real failure always comes with a history like this one. If the search finds
none, the result stays `skipped`.

## Strengthening a workflow with a checked invariant

An **invariant** is a fact that is true at the start and stays true after every
command. To supply one, write it as a function that takes a state and returns a
Boolean. Then attach it to your rule with the `Invariant` attribute. This page
calls such a function a **helper**.

The storage workflow needs the fact that a stored value is even, so the helper is
`IsEven` in C# and `isEven` in F#:

```csharp
closed record Status;
sealed record Empty : Status;
sealed record Stored(int Value) : Status;
sealed record Released : Status;

closed record Command;
sealed record Save(int Value) : Command;
sealed record Release(int Key) : Command;
sealed record Retry : Command;

static Status Initial() => new Empty();

static Status SaveEven(Status state, Command command) =>
    command is Save s && s.Value % 2 == 0 ? new Stored(s.Value) : state;

static bool IsEven(Status state) => state is not Stored s || s.Value % 2 == 0;

[StateMachine(nameof(SaveEven), nameof(Initial))]
[Invariant(nameof(IsEven))]
static bool CheckedParity(Status before, Command command, Status after) =>
    before is not Stored { Value: 3 };
```

<div class="fs-alt"></div>

```fsharp
type Status = Empty | Stored of int | Released
type Command = Save of int | Release of int | Retry

let saveEven state command =
    match command with
    | Save value when value % 2 = 0 -> Stored value
    | _ -> state

let isEven = function Stored value -> value % 2 = 0 | _ -> true

[<StateMachine(nameof saveEven, nameof Status.Empty); Invariant(nameof isEven)>]
let checkedParity before (_: Command) (_: Status) =
    match before with
    | Stored 3 -> false
    | _ -> true
```

Read `IsEven` as "nothing is stored, or the stored value is even". The rule
`CheckedParity` is the one that got stuck before. Now it proves:

```text
ok   checkedParity (nint 64): proved (all finite histories)
```

You aren't asking the prover to trust the helper. The checker proves that the
helper accepts the empty state and verifies that every command preserves it. Then,
in part 2 of the induction, it needs to consider only states where the helper
holds. `Stored 3` isn't one of them. That rules out a stored value of 3 for every
finite history.

### Helpers for other kinds of rule

A helper also works with rules about a state and with rules that
[watch for a command](state-machines.md#what-the-flag-remembers). In the
[C# shipping example](../../tests/histories-data-csharp/Orders.cs), an order goes
from `Pending` to `Paid` to `Shipped`, and shipping copies the amount from `Paid`.
The F# version uses `Paid of int` and `Shipped of int`. The rule checks the
shipped amount, so the helper checks the payment it came from.

```csharp
static bool ValidPayment(Status state) => state is not Paid p || p.Amount > 0;

[StateMachine(nameof(Apply), nameof(Initial))]
[Invariant(nameof(ValidPayment))]
static bool ShipsPositiveAmount(Status state) => state is not Shipped s || s.Amount > 0;
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the shipping workflow with Paid and Shipped cases"
let validPayment = function Paid amount -> amount > 0 | _ -> true

[<StateMachine(nameof apply, nameof initial); Invariant(nameof validPayment)>]
let shipsPositiveAmount = function Shipped amount -> amount > 0 | _ -> true
```

### Several helpers

Repeat the attribute to supply several helpers. The checker proves them together
with the state predicate, which is your rule when the rule is about a state.

### When a helper is wrong

A false helper fails the annotated check, and the message names the helper. The C#
spec `InvalidPayment` attaches `ValidPayment` to a faulty transition that accepts
a payment of zero:

```text
FAIL InvalidPayment (nint 64): [Invariant] 'ValidPayment' fails at Sales::ValidPayment when history = [Pay(0, true)], state = Pending -> Paid(0)
```

After `Pay(0, true)` the order is `Paid(0)`, and `ValidPayment` says that a paid
amount is positive.

If the prover can't decide whether a helper holds, the proof stays open.

### What a helper must look like

A helper is a static method in the same type or module as the rule. It takes one
state and returns a Boolean. These can't establish a helper:

- a method that doesn't exist, or a misspelled name
- an invalid signature, such as extra parameters
- contract blocks, such as `Contract.Requires`, in the helper
- `Prove.Assume`, which would limit the states instead of checking them

Some workflows are small enough for the prover to
[visit every reachable state](#how-history-checks-work). For these finite graphs,
it checks each helper at every reachable state, including the initial state.

## Automatic bounds for workflow states

You don't always need a helper. When the first induction fails, the prover looks
for facts of its own.

In the workflow below, only a positive `Save` can create a `Stored` state. The
type also allows values that no command produces, such as `Stored(-1)`. The rule
says that −1 is never stored. Can the checker rule out a stored value of −1 before
any command, without an explicit invariant?

```csharp
closed record Status;
sealed record Empty : Status;
sealed record Stored(int Value) : Status;
sealed record Released : Status;

closed record Command;
sealed record Save(int Value) : Command;
sealed record Release(int Key) : Command;
sealed record Retry : Command;

static Status Initial() => new Empty();

static Status Apply(Status state, Command command) => (state, command) switch
{
    (Empty, Save s) when s.Value > 0 => new Stored(s.Value),
    (Stored s, Release r) when s.Value == r.Key => new Released(),
    _ => state
};

[StateMachine(nameof(Apply), nameof(Initial))]
static bool WithoutInvariant(Status before, Command command, Status after) =>
    before is not Stored { Value: -1 };
```

<div class="fs-alt"></div>

```fsharp
type Status = Empty | Stored of int | Released
type Command = Save of int | Release of int | Retry

let apply state command =
    match state, command with
    | Empty, Save value when value > 0 -> Stored value
    | Stored value, Release key when value = key -> Released
    | _ -> state

[<StateMachine(nameof apply, nameof Status.Empty)>]
let withoutInvariant before (_: Command) (_: Status) =
    match before with
    | Stored -1 -> false
    | _ -> true
```

It can. The checker infers and proves `Stored.Value > 0` in C# and `Stored.item > 0`
in the [F# storage workflow](../../tests/histories-data-fsharp/Orders.fs). The
result tells you which fact it used:

```text
ok   withoutInvariant (nint 64): proved (all finite histories) (inferred and proved Stored.item > 0)
```

`item` stands for the unnamed field of the F# case `Stored of int`.

The inferred fact limits what can be **stored**. The checker still considers
attempts to save −1 and zero. The guard `when value > 0` ignores them.

In the [C# shipping example](../../tests/histories-data-csharp/Orders.cs), the
rule `InferredPayment` checks only shipments. The prover derives `Paid.Amount > 0`
to show that shipping copies a positive amount. This is the same fact that
`ValidPayment` stated by hand.

**In C#**, use C# 15 `closed record` when the cases share a base type. Seal each
case to close the hierarchy, so that no other case can exist. Here `Status` and
`Command` are reference types, so the workflow checks only their non-null
instances.

## Comparing fields and nested payloads

A withdrawal may have a different limit on every command. A fixed upper bound,
such as "at most 500", can't express the rule that each approved payment fits
**its own limit**. Store the payment and its limit together in the approved state,
and compare the two fields.

The [C# example](../../tests/histories-data-csharp/Orders.cs) creates a payment
when approving the command. The [F# example](../../tests/histories-data-fsharp/Orders.fs)
takes the payment record directly from the command.

```csharp
closed record State;
sealed record Empty : State;
sealed record Payment(int Amount);
sealed record Approved(Payment Payment, long Limit) : State;

closed record Command;
sealed record Approve(int Amount, long Limit) : Command;
sealed record Reset : Command;

static State Initial() => new Empty();

static State Apply(State state, Command command) => command switch
{
    Approve a when a.Amount > 0 && a.Amount <= a.Limit =>
        new Approved(new Payment(a.Amount), a.Limit),
    Reset => new Empty(),
    _ => state
};

[StateMachine(nameof(Apply), nameof(Initial))]
static bool ApprovedWithinLimit(State before, Command command, State after) =>
    before is not Approved a || a.Payment is { Amount: > 0 } && a.Payment.Amount <= a.Limit;
```

<div class="fs-alt"></div>

```fsharp
type Payment = { Amount: int }
type Status = Empty | Approved of payment:Payment * limit:int64
type Command = Approve of Payment * int64 | Reset

let apply state command =
    match command with
    | Approve (payment, limit) when payment.Amount > 0 && int64 payment.Amount <= limit ->
        Approved (payment, limit)
    | Reset -> Empty
    | _ -> state

[<StateMachine(nameof apply, nameof Status.Empty)>]
let approvedWithinLimit before (_: Command) (_: Status) =
    match before with
    | Approved (payment, limit) -> payment.Amount > 0 && int64 payment.Amount <= limit
    | _ -> true
```

The rule checks the state **before** the next command. The prover has to show that
the earlier approval established a positive amount within the stored limit. It
finds both facts:

```text
ok   approvedWithinLimit (nint 64): proved (all finite histories) (inferred and proved Approved.payment.Amount > 0, Approved.payment.Amount <= Approved.limit)
```

The linked F# tests also prove `Held.amount <= Held.balance` for the separate
`heldWithinBalance` rule.

### A transition that breaks the limit

Both files have a faulty transition that accepts an amount of 11 against a limit
of 10. The C# rule `OverLimit` fails on it:

```text
history = [Approve(11, 10), Reset]
```

`Approve(11, 10)` stores the bad payment. The rule looks at the state before a
command, so it takes a second command, `Reset`, for the bad state to show up.

### A payment that may be missing

In C#, `Approved.Payment` is a reference, so it could be null. The prover checks
`Approved.Payment != null` separately.

The C# file has a transition that can store null. With it:

- The rule `OptionalPayment` allows a missing payment, and it proves. The reported
  fact is weaker: `Approved.Payment.Amount > 0 when Approved.Payment != null`.
- The stronger rule `MissingPayment` fails on `[Approve(0, 10), Reset]`, because
  that approval stores no payment.

## Run the examples

Build the examples from the repository root, then run the rules from this page.
`--only` picks one rule by its exact name.

```sh
dotnet build tests/histories-data-fsharp -c Release
dotnet build tests/histories-data-csharp -c Release
dotnet prove tests/histories-data-fsharp/bin/Release/net10.0/Specs.dll --only withoutInvariant
dotnet prove tests/histories-data-fsharp/bin/Release/net10.0/Specs.dll --only checkedParity
dotnet prove tests/histories-data-csharp/bin/Release/net10.0/Specs.dll --only InferredPayment
dotnet prove tests/histories-data-csharp/bin/Release/net10.0/Specs.dll --only ShipsPositiveAmount
dotnet prove tests/histories-data-csharp/bin/Release/net10.0/Specs.dll --only InvalidPayment
```

| Rule | Expected result |
| --- | --- |
| `withoutInvariant` | Proves, with the inferred fact `Stored.item > 0`. |
| `checkedParity` | Proves with the helper `isEven`. |
| `InferredPayment` | Proves, with the inferred fact `Paid.Amount > 0`. |
| `ShipsPositiveAmount` | Proves with the helper `ValidPayment`. |
| `InvalidPayment` | Fails on purpose: `[Invariant] 'ValidPayment' fails` after `Pay(0, true)`. |

To see the message from the top of this page, run `--only needsParity` on the F#
project.

## Which facts the prover looks for

You can skip this section unless you want to know why a fact wasn't found.

When the first induction fails, the checker tries these comparisons for each
integer field:

- against zero
- against constants from the transition
- against other fields of the same state case

It compares signed and unsigned values at a common width that preserves both
values. It also tries [equalities and sums](workflow-identities.md#identity-retries-and-balances)
of fields. These comparisons can't express a fact such as "the value is even".

The search has limits:

| What | Limit |
| --- | --- |
| Nested object references to follow | 3 |
| Fields per case | 24 |
| Thresholds (numbers to compare with) | 8 |
| Candidate facts | 96 |

These limits affect only which facts are found. A successful proof still covers all
allowed values and all finite histories.

A candidate fact goes through these steps before the prover relies on it:

1. The checker rejects candidates that fail initially or after a step.
2. It rechecks the remaining facts together, as one combined claim.
3. Only a combined claim that is proved without using your rule or its helpers can
   strengthen the induction.
4. The report omits extra facts when the checker can recheck a smaller set.

[Workflow discovery](discover-contracts.md#discovering-business-invariants), which
suggests rules for you, still requires a finite graph. For a workflow with data
like the ones on this page, write an explicit `[StateMachine]` spec.

## How history checks work

You don't need this section to write rules. It explains what a proof covers, and
why some checks are skipped.

The prover starts with the initial state and an empty history. From there it uses
one of two methods.

| Method | When it is used |
| --- | --- |
| **Visit every reachable state** (the graph algorithm) | Commands are finite, and the attribute names an enum member or a fieldless case directly. The finite [record model](state-machines.md#record-states) also uses it, with a pure initializer. |
| **Induction** | The state or command has [richer data](state-machines.md#guards-and-data-carrying-states), or a pure initializer returns an enum or a fieldless union. |

### Visiting every reachable state

The prover works outwards from the starting state. For each reachable combination
of state and watched-command flag, it checks your rule and the safety of the
transition for every command. Safety means that the transition runs without an
error and returns a valid state. Then it asks Z3, the solver, for a command that leads to a combination it
hasn't seen yet. It visits new combinations in breadth-first order, so all states
one command away come before those two commands away.

Once no new combination is reachable, no command can lead outside the visited set.
This proves safety for all finite histories, including cycles and retries.

It does not establish that an order eventually ships. A rule can say that shipping
is allowed only after payment. It can't say that shipping will happen.

"Every command" means:

- **Enum commands** include every bit pattern, even unnamed values such as
  `(Command)42`.
- **Union commands** range over all declared cases. In this method each case can
  have one payload: a Boolean, `uint64`, CLR enum or fieldless F# reference union.
  Enum payloads include unnamed values as well.
- **Each step can use a different value**, even when repeating the same case.

A union transition must return a declared state case. Returning
`Unchecked.defaultof<Status>` (null) fails the check.

### Induction and the search for a failure

Induction is described [at the top of this page](#what-a-hypothetical-predecessor-means).
If it fails, the prover looks for [facts of its own](#which-facts-the-prover-looks-for)
and tries again. If induction still fails, it searches from the initial state
through six commands for a real failure.

### Limits

**Size.** The checker skips exploration beyond 256 distinct state and flag
combinations. This limits the size of the reachable set. There is no limit on the
number of commands in the histories that a proof covers.

**Time.** A timeout or undecided query leaves the proof open.

**What to keep in the state.** Put the complete workflow state in the enum value,
union case or record. Keep data that affects later decisions in the model. Removing
it can change the property being checked.

**Types.** F# struct unions (marked `[<Struct>]`) are unsupported.

**Code.** Use inline helpers, meaning functions whose code the prover can follow,
and handle unexpected commands in the transition itself. These are unsupported:

| Unsupported | What it is |
| --- | --- |
| Mutable static inputs | Reading a static field that can change. |
| Contract summaries | Relying on a called method's contract, such as `Contract.Ensures`, in place of its code. |
| Quantifiers | A condition about every element of a collection, such as [`Contract.ForAll`](arrays.md#quantifiers). |
| Loop summaries | Covering a [loop](loops.md) by a fact about all its iterations. |
| Explicit bounds | `Prove.UpTo`. |
| `Prove.Assume` | Limiting the inputs. |

**Replay.** The CLI prints a failing history. Automatic
[`--replay`](replay.md) of histories is unsupported, so repeat the commands
yourself to reproduce a failure.

### Other messages

| Message | What it tells you |
| --- | --- |
| `state machine exceeds 256 reachable states including history flags` | The workflow has too many reachable states to visit. |
| `could not close the workflow within 256 case and flag combinations` | The same limit, during induction. Here states count by case, whatever values they carry. |
| `could not validate every construction path for ...` | The search couldn't tell how a command object can be created. See [constructor guarantees](workflow-identities.md#constructor-guarantees-and-command-histories). |
| `cannot restrict histories with Assume` | The transition, rule or helper uses `Prove.Assume`. |
