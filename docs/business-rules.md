# Checking business rules

Can a reviewer approve their own expense after a colleague reopens it?
Checking the current user's role answers only part of the question. The
workflow must also remember who submitted the expense.

For [Microsoft RulesEngine JSON](#check-microsoft-rulesengine-json), try the discount example.
To [draw a workflow and check JSON rules](#diagram-a-workflow-and-check-external-rules), start with the order example.
For rules written in code, try these two examples. The [expense workflow](#try-the-expense-workflow)
shows how to state a rule and read a failure. The
[radio playlist](#radio-playlists-and-a-bounded-queue) adds lists, limits and
questions such as "can this state ever happen?" Choose C# or F# above any
example. The commands for the full workflows use the repository's F# projects.
You can also run the C# examples in a [proof project](how-to/index.md#set-up-a-proof-project)
named `Specs`. Put each rule inside the class that defines its transition.

If you haven't written a spec before, do the [tutorial](tutorial/index.md)
first. It takes a few minutes and explains `[Prove]`.

## How a workflow check works

You describe a workflow with ordinary code, in three parts:

- A **state**: everything the workflow remembers, such as an expense's status
  and who requested it.
- A **command**: something a person or system asks for, such as `Approve`.
- A **transition**: a function that takes the current state and a command and
  returns the next state. It must be pure, meaning it only computes a result
  and changes nothing else.

You then write a rule as a function that returns `true` when all is well, and
mark it with `StateMachine`. The first argument names the transition to
check and the second names the initial state or a function that creates it.
For separate decision and fold functions, use an
[aggregate rule](#wire-an-aggregate-decision-to-its-fold).

DotNetProve looks for a sequence of commands, of any length, that breaks the
rule. These words come up in the results:

| Word | Meaning |
| --- | --- |
| History | A sequence of commands from the starting state, such as `[Submit(UserA), Approve(UserB)]`. |
| Reachable | Some history leads to this state. |
| Witness | A concrete history that shows a state is reachable. |
| Invariant | A fact that is true at the start and stays true after every command. |
| Induction | How the prover covers histories of every length. It shows the rule holds at the start, then shows that no single command can break it. |

The [glossary](concepts/index.md#words-used-in-these-docs) covers general terms
such as proof and counterexample.

## Try the expense workflow

An expense starts as a draft. Someone submits it, and a different person
approves or rejects it. A rejected expense can be reopened. The transition
keeps the original requester's ID when that happens. Both versions use
unsigned 64-bit IDs, so the proof covers every possible user.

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
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/histories-identities/Orders.fs"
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
```

The last line ignores any command that doesn't fit the current status.

### Build it

You need a clone of the repository, the .NET 10 SDK and Z3, the solver that
DotNetProve uses. [Run from source](cli.md#run-from-source) covers all three.
Run the repository commands from its root. Start with the complete
[F# expense example](../tests/histories-identities/Orders.fs), which includes
a faulty version for comparison.

```sh
dotnet build tests/histories-identities -c Release
specs=tests/histories-identities/bin/Release/net10.0/Specs.dll
```

The commands below start the prover with
`dotnet run -c Release --project src/DotNetProve --` instead of `dotnet prove`.
That way the prover and the example come from the same version of the code.

### Check two rules

The first rule says that an approved expense has two different people on it:

```csharp
    [StateMachine(nameof(apply), nameof(initial))]
    static bool separation(Expense state) =>
        state.Status != Status.Approved || state.Requester != state.Approver;
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/histories-identities/Orders.fs"
[<StateMachine(nameof apply, nameof initial)>]
let separation (state: Expense) =
    state.Status <> Approved || state.Requester <> state.Approver
```

The first comparison lets every unapproved state pass. For an approved
expense, the two IDs must differ.

That rule alone has a gap. Suppose reopening an expense replaced the
requester with whoever reopened it. The original requester could then approve
their own expense, and the two stored IDs would still differ. The second rule
closes the gap by comparing the state before and after each command:

```csharp
    [StateMachine(nameof(apply), nameof(initial))]
    static bool preservesRequester(Expense before, Command cmd, Expense after) =>
        before.Status == Status.Draft || before.Requester == after.Requester;
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/histories-identities/Orders.fs"
[<StateMachine(nameof apply, nameof initial)>]
let preservesRequester (before: Expense) (cmd: Command) (after: Expense) =
    before.Status = Draft || before.Requester = after.Requester
```

Once the expense has left `Draft`, the requester never changes.

For C#, put `Expenses` and the two rules in `Class1.cs`. From the repository
root, set `specs` to your project's DLL. For example, if `Specs` is next to
the checkout, run these commands in place of the F# build above.

```sh
dotnet build ../Specs -c Release
specs=../Specs/bin/Release/net10.0/Specs.dll
```

Now check both rules with the same commands in either language.

```sh
dotnet run -c Release --project src/DotNetProve -- "$specs" --widths 32,64 --only separation
dotnet run -c Release --project src/DotNetProve -- "$specs" --widths 32,64 --only preservesRequester
```

`--only` picks one spec by name. `--widths 32,64` repeats the check for 32-bit
and 64-bit processes, so each spec prints two lines. Times will vary.

```text
ok   separation (nint 32): proved (all finite histories) [2351 ms]
ok   separation (nint 64): proved (all finite histories) [2268 ms]
```

"All finite histories" means the rule holds after any number of commands, sent
by any users, in any order.

### See a rule fail

For this section and discovery, use the [repository build](#build-it) of
`tests/histories-identities` for `$specs`. The file has a faulty transition
named `broken`. After an expense is
reopened, it compares the approver with the person who reopened it instead of
the requester. The spec `selfApproval` applies the "two different people" rule
to it.

```sh
dotnet run -c Release --project src/DotNetProve -- "$specs" --widths 32,64 --only selfApproval
```

This prints `FAIL` and exits with code 1. The `history` in the message is the
sequence that breaks the rule:

```text
Submit(UserA) → Reject(UserB) → Reopen(UserC) → Approve(UserA)
```

1. User A submits the expense.
2. User B rejects it.
3. User C reopens it, so `broken` now remembers C.
4. User A approves it. A differs from C, so the approval goes through, and A
   has approved their own request.

`UserA`, `UserB` and `UserC` are labels for three different users. The end of
the message lists the actual ID chosen for each. For a C# failure of the same
kind, try the [cancelled order that ships without payment](examples.md#order-histories).

### Let the prover suggest rules

If you have a workflow but no written rules, the prover can list what the code
does today. This is called discovery.

```sh
dotnet run -c Release --project src/DotNetProve -- "$specs" --widths 32,64 \
  --suggest --only apply --suggest-initial initial --suggest-specs --suggest-budget 15000
```

| Option | What it does here |
| --- | --- |
| `--suggest` | Turns discovery on. |
| `--only apply` | Looks at the transition named `apply`. |
| `--suggest-initial initial` | Starts from the state returned by the function `initial`. |
| `--suggest-specs` | Also prints each rule as a spec you can paste into your code. |
| `--suggest-budget 15000` | Allows 15 seconds of searching. The default is 1 second. |

Among the results, look for this line. It is the `separation` rule in words:

```text
Invariant  When Status = Approved, Requester <> Approver.
```

Discovery reports what the code **does**, and only you know whether that is
what it **should** do. If the code has a bug, the bug can show up as a
suggested rule. Compare each line with your policy before you keep it. The
[discovery guide](topics/discover-contracts.md#discovering-business-invariants) explains the rest
of the report.

## Check Microsoft RulesEngine JSON

Which discount applies to an order worth exactly 1,000? In
[discounts.json](../examples/rules-engine/discounts.json), `Standard` uses
`input1.Amount <= 1000` and `LargeOrder` uses `input1.Amount >= 1000`.
Both match. If the shop promises exactly one discount per order, that
boundary is a bug.

The `rules-engine` command reads [Microsoft RulesEngine](https://github.com/microsoft/RulesEngine)
conditions and the compiled [Customer](../examples/rules-engine/Customer.cs)
model. `--type Orders.Customer` binds `input1` to the type in `--input`.
The checker reads field types and getter IL without running the assembly.
You can change the JSON and check it again without rebuilding the model.

From a checkout with [Z3 configured](cli.md#run-from-source), build both
projects once. This also works if the installed tool lacks `rules-engine`.

```sh
dotnet build src/DotNetProve -c Release -o out/tool
dotnet build examples/rules-engine -c Release -o out/customers
tool=out/tool/DotNetProve.dll
model=out/customers/Customers.dll
rules=examples/rules-engine/discounts.json
dotnet "$tool" rules-engine "$rules" --input "$model" --type Orders.Customer
```

The first run exits with code 1. The report shows one input where both
rules match. Every amount still gets at least one discount.

```text
Discounts on Orders.Customer (independent input members) | enabled: Standard, LargeOrder
refuted  no overlaps
  input1 = {"Amount":1000}  matches = ["Standard","LargeOrder"]
proved  no gaps
proved  reachable 'Standard'
proved  reachable 'LargeOrder'
```

Give the boundary to `LargeOrder` in a temporary copy and check it again.

```sh
sed 's/<= 1000/< 1000/' "$rules" > out/fixed.json
dotnet "$tool" rules-engine out/fixed.json --input "$model" --type Orders.Customer --report json
```

All four results should now say `proved`. Change `>= 1000` to `> 1000`
in the copy and the same amount becomes a gap with `matches: []`.

### Choose the discount policy

RulesEngine can return several matches. Choose the checks that reflect your
policy with `--checks`. The default runs all three.

| Check | What `proved` means |
| --- | --- |
| `overlaps` | At most one enabled rule matches each input. |
| `gaps` | At least one enabled rule matches each input. |
| `reachability` | The named rule matches at least one input. Each enabled rule gets its own result. |

For stackable discounts that must cover every order, use
`--checks gaps,reachability`. If the file contains several workflows, select
one by exact `WorkflowName` with `--name Discounts`. The command accepts a
single workflow object or an array. It checks one decision on one input.
For a sequence of commands, see [workflow diagrams](#diagram-a-workflow-and-check-external-rules).

In CI, use `--report json`. Verify `workflow`, `inputType`, `members`,
`rules` and `disabled`. Check every requested entry in `results`, including
each named reachability result. A refuted overlap or gap includes one
`witness` and all its `matches`. An unreachable rule has no matching input.
Exit 0 means every requested check proved. Exit 1 means a failed or
unresolved check. Exit 2 indicates an input, configuration or launch error.
A missing report or an `unresolved` result leaves the claim open.

### Supported RulesEngine expressions

- Use flat `Rules` with unique `RuleName` values and a Boolean `Expression`.
  `RuleExpressionType` defaults to `LambdaExpression`. `Enabled: false`
  excludes a rule. At least one rule must be enabled. `SuccessEvent`,
  `ErrorMessage` and `ErrorType` are metadata. The proof covers conditions,
  leaving actions and application behavior outside its scope.
- Supply one non-null, concrete, flat model. Use exact public field or
  simple field-backed property names, including F# record fields. Use
  `/` for nested types. Each referenced member varies independently over
  all its values. Constructor constraints, validation and correlations
  between members are outside the model. Confirm that a reported input
  can reach your application.
- Use signed `Int32` comparisons (`==`, `!=`, `<`, `<=`, `>`, `>=`), Boolean
  members, `true`, `false`, `!`, parentheses, `&&` and `||`. `AND`, `OR`,
  `and` and `or` also work. Compare a string field with `null` or a plain
  double-quoted literal using `==` or `!=`, for example
  `input1.Country == "india" AND input1.Amount >= 5000`. Equality is
  case-sensitive. String inputs include null, empty and unlisted values.
- Use at most 512 tokens per expression. The checker rejects unsupported
  features such as escaped characters inside string literals, arithmetic,
  decimal prices, method calls, nested rules, scoped parameters, actions
  and additional inputs. A proof assumes the supported expression semantics.
  The [compatibility tests](../tests/rules-engine.py) replay concrete
  witnesses with RulesEngine 6.1.0.

## Diagram a workflow and check external rules

Can a retry ship an order without payment? The `--workflow` command reads a
JSON file, explores the compiled transition from the chosen initial state
and produces a Markdown report with a Mermaid diagram. You can change the
policy and check the same DLL again. The JSON describes requirements.
It does not change the application's runtime decisions.

### Run the order example

Use the [.NET 10 SDK or newer](get-started/index.md#install) and a checkout
with [Z3 set up for source builds](cli.md#run-from-source). Run these commands
from the repository root in Bash or Zsh. They build the local CLI so you can
try the feature even if your installed `dotnet prove --help` lacks `--workflow`.

```sh
dotnet build src/DotNetProve -c Release -o out/workflow-tool
dotnet build tests/histories -c Release
tool=out/workflow-tool/DotNetProve.dll
orders=tests/histories/bin/Release/net10.0/Specs.dll
dotnet "$tool" "$orders" --workflow tests/histories/workflow.json > out/orders.md
```

Open `out/orders.md` in a Markdown preview with Mermaid support. Look for
`proved` next to all three rules. Only commands that change state appear
as arrows. The grey `Invalid` state is unreachable from `Pending`.

The [policy file](../tests/histories/workflow.json) selects the
[`Apply` method on `Orders`](../tests/histories/Orders.cs). Each rule names
a state and the property you expect to hold.

```json
{
  "target": "Orders::Apply",
  "initial": "Pending",
  "rules": [
    { "id": "payment", "kind": "requires", "state": "Shipped", "command": "Pay" },
    { "id": "cancellation", "kind": "terminal", "state": "Cancelled" },
    { "id": "validity", "kind": "unreachable", "state": "Invalid" }
  ]
}
```

### See how a retry bypasses payment

The same DLL contains a second transition, `Orders::Broken`. Change only
the target in a copy of the policy and rerun the check in the same shell.

```sh
sed 's/Orders::Apply/Orders::Broken/' tests/histories/workflow.json > out/broken.json
dotnet "$tool" "$orders" --workflow out/broken.json > out/broken.md
```

Expect exit code 1. Open `out/broken.md` and follow the red arrows.
`Retry` moves the order from `Cancelled` to `Paid` without a `Pay` command.
The shipping step still sees the status it expects.

![The red path goes from Pending through Cancelled and Paid to Shipped using Cancel, Retry and Ship.](images/workflow-retry.png)

| Rule | What the broken transition does |
| --- | --- |
| `payment` | `Cancel, Retry, Ship` reaches `Shipped` without `Pay`. |
| `cancellation` | `Cancel, Retry` leaves `Cancelled`. |
| `validity` | No command history reaches `Invalid`. This rule still holds. |

To try the example with an agent, use the [workflow prompt](agents/prompts.md#diagram-an-order-workflow).
Run `dotnet "$tool" skill` to locate the skill bundled with this build.

### Bind rules to your code

Use the full type or F# module name and the case-sensitive, unambiguous
method name in `target`. The transition must be a pure, non-generic static
method taking a state and a command and returning a state. It needs no
annotations. Use a named enum value or a fieldless F# union case for
`initial` and each rule's `state`. Each `id` must be unique. Set `rules`
to `[]` for a diagram alone.

If an enum declares `Pending = 0` and `Created = 0`, either name selects
the same state. You can also use aliases for a command or its enum payload.
The diagram and witness steps use the first declared name for each value.
In JSON, `initial` keeps the policy spelling and `views[].initial` names
the matching node in the graph.

For example, the [F# version](../tests/histories-unions/Orders.fs) uses
`UnionOrders::apply` and `UnionOrders::broken`. The function name starts with
a lowercase letter. Its state union has no `Invalid` case, so use only the
`payment` and `cancellation` rules from the example.

| Kind | What the checker asks |
| --- | --- |
| `requires` | Does every history reaching `state` include `command`? The command may have been ignored. To require successful payment, model that outcome in the state. |
| `terminal` | Once the workflow reaches `state`, does every command leave it there? |
| `unreachable` | Is there no history reaching `state`, including the empty history? |

Commands can be enums or F# reference unions with the finite payloads
supported by [workflow discovery](topics/discover-contracts.md#what-discovery-needs).
For example, `Approve` matches every payload and `Approve(Manager)` matches
only that role. For unnamed enum commands the diagram shows a representative
value per destination. For record states or transitions needing induction,
use a [state machine spec](topics/state-machines.md).

### Read a workflow report in CI

To get a separate graph and verdicts for each native width, run the same
check with JSON output.

```sh
dotnet "$tool" "$orders" --workflow tests/histories/workflow.json \
  --widths 32,64 --report json > out/orders.json
```

In `out/orders.json`, check `views[].width` for both 32 and 64. Within
each view, match `checks[].rule.id` to the policy and read `checks[].status`.
Each `refuted` rule has a `witness` containing steps with `from`,
`command` and `to`. An empty witness means the initial state broke the rule.

- Exit 0 means every requested rule was `proved` or you requested only a diagram.
- Exit 1 includes `refuted` rules and `vacuous` rules where a prerequisite or
  terminal check names an unreachable state. If exploration is incomplete at
  any width, the JSON contains `status: "unresolved"` and a reason, with no
  graph. This includes timeouts, exceeding 256 reachable states and paths
  that depend on a [software-only hardware assumption](support.md#hardware-intrinsics).
- Exit 2 means the CLI could not set up the check. Read the diagnostic on
  stderr. If the solver fails to launch, the JSON report includes an `error`
  and no graph.

The workflow run checks only the external policy. Run the usual proof
command separately for annotations in the assembly.

## Wire an aggregate decision to its fold

A reservation should write once. If the same caller retries, both a second
write and a deferred reply can leave the same owner in place. Check the
action as well as the state to catch the extra write.

```fsharp
module Reservation

type Action<'event> = PersistEvent of 'event | DeferEvent of 'event
type Command = Reserve of int
type Event = Reserved of int | Unavailable
type State = { Owner: int option }

let initial () = { Owner = None }

let decide (Reserve id) state =
    match state.Owner with
    | None -> PersistEvent (Reserved id)
    | Some owner when owner = id -> DeferEvent (Reserved id)
    | Some _ -> DeferEvent Unavailable

let fold event state =
    match event with
    | Reserved id -> { Owner = Some id }
    | Unavailable -> state

[<Aggregate(nameof decide, nameof fold, nameof initial)>]
let reserveOnce (before: State) (Reserve id) (action: Action<Event>) (after: State) =
    match before.Owner, action, after.Owner with
    | None, PersistEvent (Reserved who), Some owner -> id = who && owner = id
    | Some old, DeferEvent (Reserved who), Some owner -> old = id && who = id && old = owner
    | Some old, DeferEvent Unavailable, Some owner -> old <> id && old = owner
    | _ -> false
```

Put the rule, initializer and two functions in the same module. The three
names in `Aggregate` select the functions. DotNetProve starts at `initial ()`,
runs `decide command before`, extracts the event from either action, then
runs `fold event before`. The rule receives the original action and the
returned state. Each successor becomes the starting point for another
command. A single-argument rule such as `let valid (state: State) = ...`
checks the initial state and every successor. You can strengthen either
rule with a checked [invariant](topics/workflow-invariants.md).

Change the same-owner branch to return `PersistEvent (Reserved id)`.
Two identical reservations now break the rule on `PersistEvent` even
though the owner stays the same.

The checker accepts pure static functions over supported workflow states
and commands. It checks the two functions for purity separately. Even an
event freshly allocated by `decide` must remain unchanged during `fold`.
The action must be an F# reference union. A single `PersistEvent` case is
enough. Each handled case carries one reference event of the type accepted
by the fold. For FCQRS envelopes, the prover supplies `CommandDetails` and
`EventDetails`. The rule receives the command payload.
Reading other envelope fields or encountering an unsupported action such
as a batch leaves the proof unresolved.

See the [FCQRS example](https://github.com/OnurGumus/DotNetProve/tree/main/experiments/fcqrs/aggregate)
for wrappers around an existing assembly. Check deferred neutrality explicitly
with a rule requiring `before = after` on `DeferEvent`. Together with a
deterministic fold, this explains why omitting deferred events from an
ordered replay preserves state. The proof covers the requested actions and
their folds. Journal delivery, snapshots and saga execution remain outside it.

## Radio playlists and a bounded queue

A radio station queues songs and plays them in order. This
[example](../tests/radio/Radio.fs) has a small queue of track numbers, so start
there. The project also has a [fuller station](#choosing-the-next-song) with
songs, airtimes and a catalog.

The F# queue stores a list. C# uses two slots and a count. Only the first
`Count` slots contain queued tracks, so a track numbered zero is valid.
In C#, put the rules below inside `Radio`.

```csharp
static class Radio
{
    sealed record Playlist(long First, long Second, int Count, bool Locked);
    abstract record Command;
    sealed record Cue(long Track) : Command;
    sealed record Play : Command;
    sealed record Lock : Command;

    static Playlist initial() => new(0, 0, 0, false);

    static Playlist step(Playlist state, Command command) => command switch
    {
        Cue c when !state.Locked && state.Count == 0 =>
            new(c.Track, 0, 1, false),
        Cue c when !state.Locked && state.Count == 1 =>
            new(state.First, c.Track, 2, false),
        Lock => new(state.First, state.Second, state.Count, true),
        Play when state.Count > 0 =>
            new(state.Second, 0, state.Count - 1, state.Locked),
        _ => state
    };
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt compiled and proved in tests/radio/Radio.fs by tests/mcp.py"
type Playlist = { Tracks: int64 list; Locked: bool }
type Command = Cue of int64 | Play | Lock
let initial () = { Tracks = []; Locked = false }
let step state command =
    match command with
    | Cue n when not state.Locked && state.Tracks.Length < 2 ->
        { state with Tracks = state.Tracks @ [n] }
    | Lock -> { state with Locked = true }
    | Play ->
        match state.Tracks with
        | [] -> state
        | _ :: tail -> { state with Tracks = tail }
    | _ -> state
```

`Cue` adds a track to the end, unless the playlist is locked or already holds
two tracks. `Play` removes the first track, even when the playlist is locked.

### Give the prover a limit it can rely on

The queue holds at most two tracks. A rule about the queue often needs
that fact, because the prover would otherwise have to consider queues that can
never occur. State the fact as a function and attach it with `Invariant`:

```csharp
    static bool capacity(Playlist state) => state.Count >= 0 && state.Count <= 2;

    [StateMachine(nameof(step), nameof(initial)), Invariant(nameof(capacity))]
    static bool playsOne(Playlist before, Command command, Playlist after) =>
        command is not Play || before.Count == 0 || after.Count == before.Count - 1;
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt compiled and proved in tests/radio/Radio.fs by tests/mcp.py"
let capacity state = state.Tracks.Length <= 2

[<StateMachine(nameof step, nameof initial); Invariant(nameof capacity)>]
let playsOne before command after =
    match command, before.Tracks with
    | Play, _ :: rest -> after.Tracks.Length = rest.Length
    | _ -> true
```

You aren't asking the prover to trust `capacity`. It checks that the limit
holds at the start and after every command. If you removed the length check from
the F# `step`, a third `Cue` would break the invariant and the check would fail. Add
the attribute to each rule that needs the limit.

The limit applies to the queue. The number of commands is still unlimited.

The repository project checks three rules about the queue.

| Spec | What it says |
| --- | --- |
| `playsOne` | Playing a track shortens the queue by exactly one. |
| `lockBlocksCue` | Cueing a track on a locked playlist changes nothing in the queue. |
| `fifo` | Tracks play in the order they were queued ("first in, first out"). It checks the exact tracks and positions for an empty queue, one track and a full queue. |

### Run the checks

For C#, put `Radio` in your `Specs` project and rebuild it after adding
each rule. Use the same DLL path as for the expenses.

```sh
dotnet build ../Specs -c Release
dotnet prove ../Specs/bin/Release/net10.0/Specs.dll --only playsOne
```

You can also select `lockedPlaylist`, `correspondingSeeds` and `corresponds`
once you add them. The remaining commands use the complete F# project, which
also includes FIFO checks, the catalog and deliberately broken rules.

```sh
dotnet build tests/radio -c Release
radio=tests/radio/bin/Release/net10.0/Radio.dll
dotnet run -c Release --project src/DotNetProve -- "$radio" --only playsOne
dotnet run -c Release --project src/DotNetProve -- "$radio" --only fifo
```

Use `--only` with this project. It includes `overCapacity`, a check that fails on
purpose because it looks for a state that can't be reached. Checking everything at
once therefore exits with code 1.

The project also contains rules that are wrong on purpose. Those are marked
`[<ProveFails>]`, which says that a failure is the expected result. They print `ok`
followed by `fails, as it must`.

To find out whether your rules would notice a mistake in `step`, let the prover
make some. This command changes one condition in `step` at a time and lists the
rules that catch each change:

```sh
dotnet run -c Release --project src/DotNetProve -- "$radio" --only step --mutate --report json
```

`--report json` prints a report for scripts. Leave it off for readable text.
See [workflow guard mutations](topics/spec-strength.md#workflow-guard-mutations) for how to
read the result.

### Finding a reachable state

The rules so far say that something bad never happens. Sometimes you want the
opposite: proof that something **can** happen. Can a playlist be locked while
it still has tracks to play? Mark a function that describes the state you're
looking for with `[<Reachable>]`, or `[Reachable]` in C#:

```csharp
    [Reachable(nameof(step), nameof(initial)), Invariant(nameof(capacity))]
    static bool lockedPlaylist(Playlist state) => state.Locked && state.Count > 0;
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt compiled and proved in tests/radio/Radio.fs by tests/mcp.py"
[<Reachable(nameof step, nameof initial); Invariant(nameof capacity)>]
let lockedPlaylist state = state.Locked && not state.Tracks.IsEmpty
```

```sh
dotnet run -c Release --project src/DotNetProve -- "$radio" --only lockedPlaylist
```

```text
ok   lockedPlaylist (nint 64): reachable when history = [Cue(0), Lock], ...
```

Yes: queue track 0, then lock the playlist. That history is the witness. There
are three possible answers:

| Answer | Meaning | Example |
| --- | --- | --- |
| `reachable` | Here is a history that gets there. The starting state counts too, and its witness is the empty history `[]`. | `lockedPlaylist`, `emptyAtStart` |
| `unreachable` | The prover showed that no history gets there. The check **fails**, because `Reachable` says you expect the state to occur. | `overCapacity`, more than two tracks |
| Unresolved | The prover couldn't decide. When it can't settle the question by induction, it tries histories of up to six commands. Finding nothing in six commands doesn't rule out a longer history. | |

If a check is unresolved, a missing fact such as `capacity` may be the reason.
Supply it as an invariant.

#### Failures that come first

The prover reports a witness only for a workflow that is otherwise sound. Over
all histories, the transition and the function you marked must run without an
error, and every attached invariant must hold. This applies even when the
witness is `[]`. For example, if the state is reached after one command but an
invariant breaks after two, you get the two-command failure instead of a
witness.

Naming the target itself as an invariant doesn't get around this. An invariant
must hold at the start and after every command.

Put `[Throws]` and `[MustThrow]` checks on separate methods.

#### Reachability with opaque helpers

You can skip this section unless your workflow uses an
[opaque helper](reference/fsharp.md#opaque-deterministic-helpers). That is a function,
such as a hash, whose body the prover doesn't read. It assumes that the helper
changes nothing, always returns normally and gives equal outputs for equal inputs.

The prover doesn't know what such a helper returns, so a witness has to work
whatever it returns. The same commands must reach the goal for every possible
helper. The final states can differ, as long as each one satisfies the goal.
The result is marked `conditional` because it depends on the assumption about
the helper.

If a history works only when the helper returns one particular value, the prover
first tries up to three other inputs for the same number of commands. For
example, `Dial(0)` may depend on the helper while `Dial(1)` always works. It
prefers inputs that don't rely on two different arguments giving the same
result, so sending one request twice is found as a replay for every hash. It then
tries longer histories, up to six commands, until it has used a fixed amount of
solver work. That takes about five seconds on a fast machine and longer on a
slow one, but both stop at the same point. If it finds nothing better, the
question stays unresolved.

One confirmed history settles the goal even if the solver can't decide whether
another history works. Safety is checked separately without that work limit.
An exception in a later command still fails the check, and an unresolved
safety check prevents a successful verdict.

For commands built with the F# `Choice` type, the witness also records when two
commands are the same object. Two commands can hold equal values and still be
separate objects.

#### Operations it skips

Finding a witness needs exact answers. The prover skips a check that depends on
an operation it only approximates:

- `IndexOf` on a span whose length is unknown or more than 64 elements.
- `List.filter` when the condition reads record fields and the number of
  matches is approximate.

### Choosing the next song

The rest of the example decides whether a song may be queued. Each song has a
code, a title and an airtime. The station remembers when it last aired a song
and keeps a catalog of titles by code. The function `classify` gives one of
four answers, checking them in this order:

| Answer | When |
| --- | --- |
| `TooLate` | The song's airtime is at or before the last song's airtime. |
| `Repeat` | The code is in the catalog with the same title. |
| `TitleMismatch` | The code is in the catalog with a different title. |
| `FreshPick` | The code is new. |

The spec `selection` checks each answer against the clock and the catalog. The
spec `repeatPlay` adds a song to the catalog with a hashed title and checks that
the same song is then a `Repeat`, or `TooLate` if its slot has passed. It uses an
[opaque helper](reference/fsharp.md#opaque-deterministic-helpers) for the hash.

`Station.advance` is the transition that uses `classify`. It queues only fresh
picks and adds their titles to the catalog. Two specs check it:

- `updatesCatalog` checks that a newly queued song is in the catalog. It also
  checks that `Play` shortens the queue by one and sets `LastAired` to the
  airtime of the song that was played.
- `neverPlays` claims that no song ever airs. It is wrong on purpose, and the
  prover answers with a two-command history that ends in `Play`.

```sh
dotnet run -c Release --project src/DotNetProve -- "$radio" --only selection
dotnet run -c Release --project src/DotNetProve -- "$radio" --only updatesCatalog
```

#### Checking the catalog first

The [rotation variant](../tests/radio/Rotation.fs) asks the same questions in a
different order: it looks in the catalog before it looks at the clock. A late
song that is already in the catalog is therefore a `Repeat` or a
`TitleMismatch`, not `TooLate`.

Its [eight rules](../tests/radio/RotationChecks.fs) are each written twice, once
comparing answers with `=` and `<>` and once with pattern matching. Use whichever
style you prefer.

The variant hashes titles with a helper named `fingerprint`, which would throw
on a null title. The station treats a missing title as empty text, and the spec
`nonNullTitle` proves that the helper never receives null. The rules about songs
missing from the catalog use `Prove.Assume` to say so. The helper is never
called for those songs, so these proofs need no assumption about it.

### Checking a projection against the real step

A smaller model can be easier to reason about. Suppose you care only about how
many tracks are queued and whether the playlist is locked. You could write a
model with just a count and a flag, and prove rules about that. But the rules
help only if the model behaves like the real code.

To connect them, write a function that reduces a real state to a model state.
This is called a projection. Then check two things: both start in matching
states, and every command keeps them matching.

```csharp
    sealed record Model(int Count, bool IsLocked);
    static Model project(Playlist state) => new(state.Count, state.Locked);
    static Model emptyModel() => new(0, false);

    static Model modelStep(Model m, Command command) => command switch
    {
        Cue when !m.IsLocked && m.Count < 2 => new(m.Count + 1, false),
        Play when m.Count > 0 => new(m.Count - 1, m.IsLocked),
        Lock => new(m.Count, true),
        _ => m
    };

    static bool agrees(Model left, Model right) =>
        left.Count == right.Count && left.IsLocked == right.IsLocked;

    [Prove]
    static bool correspondingSeeds() => agrees(project(initial()), emptyModel());

    [StateMachine(nameof(step), nameof(initial)), Invariant(nameof(capacity))]
    static bool corresponds(Playlist before, Command command, Playlist after) =>
        agrees(project(after), modelStep(project(before), command));
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt compiled and proved in tests/radio/Radio.fs by tests/mcp.py"
let project state = { Count = List.length state.Tracks; IsLocked = state.Locked }

let agrees left right = left.Count = right.Count && left.IsLocked = right.IsLocked

[<Prove>]
let correspondingSeeds () = agrees (project (initial ())) (emptyModel ())

[<StateMachine(nameof step, nameof initial); Invariant(nameof capacity)>]
let corresponds before command after =
    agrees (project after) (modelStep (project before) command)
```

In `corresponds`, `after` comes from the real `step`. The rule says that you
get the same answer whether you run the real step and then reduce the state, or
reduce the state first and then run the model's step.

Together the two specs show that the model follows the real playlist through
every history. A rule proved for the model, such as `boundedModel` (the count
stays between 0 and 2), then holds for the real queue length too.

To see a mismatch caught, run `wrongModel`. Its model forgets the lock. After
`[Lock, Cue(0)]` it predicts one queued track, while the real queue is empty.

```sh
dotnet run -c Release --project src/DotNetProve -- "$radio" --only corresponds
dotnet run -c Release --project src/DotNetProve -- "$radio" --only wrongModel
```

When you write your own:

- Write `project` and `agrees` without calling either transition. Otherwise the
  check could end up comparing the code with itself.
- If the model has its own command type, convert the command as well.
- If the two functions take and return the same simple types, use
  [`EquivalentTo`](topics/compare-implementations.md) instead.

The model says nothing about what it leaves out. Here that includes the order
of tracks, saving to a database, task scheduling and whether your service
actually calls `step`. Check those separately.

## Using an agent

Claude Code and Codex can run these checks for you through the
[MCP server](agents/index.md). The [dotnet-prove skill](../skills/dotnet-prove/SKILL.md)
tells them how to choose a check and interpret the result.

For the expense example, an agent would use these tools:

* [`discover_rules`](mcp.md#discover-and-verify-a-workflow) suggests rules. Pass
  the transition name `apply`, the initializer `initial` and `"widths":[32,64]`.
  Read the initial state and review the proposed rules and witnesses.
* `prove_project` checks specs already in a project you trust. If the server's
  root folder is this repository, try
  `{"project":"tests/histories-identities/Specs.fsproj","method":"separation","widths":[32,64]}`.
* `prove_temporary` checks a new spec without adding it to your project. It can
  use the project's public API. Define the transition in the same type or module
  as the temporary spec, because a state machine looks for it there. It can't
  name a transition in another module.

Before you accept an answer:

* Look for a result for every method and width you asked about. An empty list, a
  skip or an unknown result means the question is still open.
* Read each status even when `expectationsMet` is true. A spec that expects to
  fail meets its expectation by finding a counterexample.
* If you see "No spec named", check the project, the exact spelling and case, the
  annotations and the build. Then retry with the commands on this page before
  deciding whether the rule holds.
* The server and your command line can be different versions of DotNetProve. Check
  which tools the server offers. If it lacks discovery or width options, use the
  commands on this page.

## Where to go next

| What do you want to know? | Where to start |
| --- | --- |
| Can two policies apply to one request, or none? | [Decision tables](topics/decision-tables.md) check for overlaps, gaps and rows that never apply. To check the answers too, return a Boolean that compares each one with your policy. |
| Which rules does my code enforce today? | [Discover invariants](topics/discover-contracts.md#discovering-business-invariants) from the transition. Review the starting state, proposed rules and witnesses. |
| Can any sequence of commands break a policy? | [Order state machines](topics/state-machines.md) show the three kinds of rule: about a state, about one step, or about whether a command has happened yet. |
| Does approval need a certain role, or a different person? | Put the role [in the command](topics/state-machines.md#commands-with-payloads). For people, use [`uint64` IDs](topics/workflow-identities.md#symbolic-identities), and the proof covers every possible user. |
| Can a retry replace the owner or lose track of the balance? | Check [identity preservation and balance equations](topics/workflow-identities.md#identity-retries-and-balances). Verify that a retry keeps the original ID, even if the other users are still different people. |
| Can retrying a command cause a second write? | [Track the decision to save](topics/workflow-identities.md#retries-and-persisted-events). Two runs can end in the same state even though one saved an event twice. |
| Is each payment within its own limit? | [Compare fields of the state](topics/workflow-invariants.md#comparing-fields-and-nested-payloads), including amounts in nested records. Decide whether a missing payment is allowed. |
| Why does the result mention a "hypothetical predecessor"? | The prover got stuck on a state that may never occur. See the [limits it works out itself](topics/workflow-invariants.md#automatic-bounds-for-workflow-states). If that isn't enough, [supply an invariant](topics/workflow-invariants.md#strengthening-a-workflow-with-a-checked-invariant). |
