# Discover and infer contracts

You have working code and no specs. What does the code already guarantee, and
which inputs break it? DotNetProve can read a compiled assembly and propose
contracts, so you don't have to start from a blank page.

There are two commands. Neither one edits your source files.

| Command | Use it to | See |
| --- | --- | --- |
| `--suggest` (discovery) | Scan your code for things it already guarantees. Each suggestion has a label that says how strong the evidence is. | [Discovering contracts](#discovering-contracts) |
| `--infer` (inference) | Get a verified `Requires` and `Ensures` for one simple method. | [Inferring contracts](#inferring-contracts) |

The [command-line guide](../cli.md#discovery-and-inference) compares their exit
codes and time limits. For a function that takes a state and a command, go to
[business invariants](#discovering-business-invariants).

A suggestion describes what the code **does**. Whether that is what it should do
is your decision, so read each one before you keep it.

## Discovering contracts

Build your project, then run:

```sh
dotnet prove Specs.dll --suggest
```

You don't need any annotations first. In VS Code, run **DotNetProve: Discover
Contracts**. Click **Review** above a method to copy a suggestion, or to verify
an edit in a private build. Applied changes stay unsaved.

### A first example

Take the method `static int Divide(int n) => 100 / n;`. Add `--only Divide` to
look at that one method. The [example project](../../tests/discovery/Examples.cs)
gives:

```text
  Proved  [Throws(typeof(global::System.DivideByZeroException))]
  Safety condition  Contract.Requires(n != 0);
  Proved under that condition  Contract.Ensures(Contract.Result<int>() == 100 / n);
  Review the input domain. Checked 1 direct caller(s) in this assembly. External callers are unknown.
```

1. The first line is a fact about today's code. The only exception that can
   leave the method is a division by zero.
2. The second line is a proposal. If callers never pass zero, nothing goes wrong.
3. The third line holds only if you accept the second.

You have a choice here. Keep the method as it is and document the exception with
line 1, or restrict the input with lines 2 and 3.

### Reading a discovery result

| Label | Meaning |
| --- | --- |
| **Proved** | The implementation meets the guarantee under the stated assumptions and requested widths. |
| **Safety condition** | The solver checked a candidate input restriction. Review the intended domain and any external callers. A following conditional guarantee depends on the restriction. |
| **Suggested** | A possible precondition or postcondition needs review. It can miss a branch guard, exclude valid inputs or overstate a result. Copy and review it manually. |
| **Required for proof** | Review a loop or recursive call for an inductive proof (one that covers any number of rounds or calls). The message gives guidance without generating an invariant or measure. An invariant is a condition that holds on every round. A measure is a number that shrinks on every round or call. |
| **Refuted** | The prover found a counterexample to the named execution or caller. This does not establish that a proposed fix works. |
| **Incomplete** | The method used its discovery budget. Remaining obligations are unknown. An obligation is something the prover still had to check. |

By default the budget is one second per method. If you see **Incomplete**, allow more time,
for example 15 seconds:

```sh
dotnet prove Specs.dll --suggest --only Divide --suggest-budget 15000
```

A missing suggestion says nothing about whether a promise holds. Existing checks
can still fail. A failed trial on a method without
annotations never becomes a passing proof or a build error.

### Which exceptions can escape

Discovery checks which exceptions can leave a method, for the inputs it accepts
today. It covers the exceptions that the prover models. Run it on a method
without annotations to look for
[`Throws`](exceptions.md#allowing-specific-exceptions) or
[`NoThrow`](exceptions.md#checking-for-exceptions). `--widths 32,64` covers both
32-bit and 64-bit processes:

```sh
dotnet prove Specs.dll --suggest --only Divide --widths 32,64
```

| Method body | Exception suggestion |
|---|---|
| `n == 0 ? 0 : 100 / n` | `NoThrow` |
| `100 / n` | `Throws` for `DivideByZeroException` |
| `x / y` | `Throws` for both `DivideByZeroException` and `OverflowException` |
| `y == 0 ? 0 : x / y` | `Throws` for `OverflowException` because the minimum integer divided by −1 overflows |

How to use a suggested list:

- Keep the whole list together. It combines the types found at all requested
  widths into one declaration.
- The list limits which exceptions may escape. It makes no promise that the
  method throws on every input.
- Argument guards that discovery recognizes are executed when it looks for
  exception types, so the exceptions they throw count.

A suggested precondition is a separate choice. For `100 / n`, requiring `n != 0`
changes which inputs the method accepts. If you accept a guard, compile it and
run discovery again before you consider `NoThrow`. A guard that is only
proposed, or an annotation that is only suggested on a helper, can't stand in
for a missing assumption.

Discovery withholds a list in two cases: a proof relies on the separate contract
of a method it calls, or a requested width stays unresolved.

### Null checks and array bounds

Discovery reads nullability information from the assembly. Take
`GetItem(int[] items, int index) => items[index]`:

- With nullable reference types enabled, `int[]` means the array is never null.
  The method only needs an index check.
- For `int[]?`, `[AllowNull] int[]` or an array with unknown nullability, the
  guard must also protect the read of `Length`:

```csharp
Contract.Requires(items != null && index >= 0 && index < items.Length);
```

<div class="fs-alt"></div>

```fsharp no-check reason="Contract in the array access function"
Contract.Requires(not (isNull items) && index >= 0 && index < items.Length)
```

By default, discovery skips suggestions that consist of a null check alone. To
include them, run `dotnet prove Specs.dll --suggest --suggest-null-checks` or
enable `dotnetProve.suggestNullChecks` in VS Code. Null guards that another
condition needs are kept either way. The setting doesn't affect verification or
`--infer`.

### Ranges and results

Discovery can also:

- compare two signed integer inputs of the same width
- relate a Boolean result to a comparison
- bound an integer result by an input or a length
- combine a start and a count into a condition for a slice

The [Window fixture](../../tests/discovery/Examples.cs) is an example of the
last one:

```csharp
public static int Window(string text, int start, int count) => text.Substring(start, count).Length;
```

<div class="fs-alt"></div>

```fsharp
let window (text: string) (start: int) (count: int) = text.Substring(start, count).Length
```

Discovery finds these two lines:

```csharp
Contract.Requires(start >= 0 && count >= 0 && count <= text.Length - start);
Contract.Ensures(Contract.Result<int>() == count);
```

<div class="fs-alt"></div>

```fsharp no-check reason="Contracts inside window"
Contract.Requires(start >= 0 && count >= 0 && count <= text.Length - start)
Contract.Ensures(Contract.Result<int>() = count)
```

The condition subtracts `start` from the length instead of adding `start` and
`count`. That keeps the check safe even if adding the two arguments would
overflow. An empty window at the end is allowed. For the text `"abc"`, a start of
3 and a count of 0 pass.

The guarantee depends on the input restriction, so review and verify both lines
together.

### Discovering business invariants

A workflow is a function that takes the current state and a command and returns
the next state. Discovery can list the rules that such a function already
enforces, for example "an order can't ship before it's paid."

#### Try it on an order

This is the transition function of the
[C# order workflow](../../tests/histories/Orders.cs):

```csharp
static Status Apply(Status state, Command command) => (state, command) switch
{
    (Status.Pending, Command.Pay) => Status.Paid,
    (Status.Pending, Command.Cancel) => Status.Cancelled,
    (Status.Paid, Command.Ship) => Status.Shipped,
    (Status.Paid, Command.Refund) => Status.Refunded,
    (Status.Invalid, _) => Status.Shipped,
    _ => state
};
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the order enums including Status.Invalid"
let apply state command =
    match state, command with
    | Status.Pending, Command.Pay -> Status.Paid
    | Status.Pending, Command.Cancel -> Status.Cancelled
    | Status.Paid, Command.Ship -> Status.Shipped
    | Status.Paid, Command.Refund -> Status.Refunded
    | Status.Invalid, _ -> Status.Shipped
    | _ -> state
```

The same file has a faulty version, `Broken`. In it, `Retry` moves a cancelled
order to `Paid`. Run discovery on both from the repository root.
`--suggest-initial` names the state where every order starts.

```sh
dotnet build tests/histories -c Release
dotnet prove tests/histories/bin/Release/net10.0/Specs.dll --suggest --only Apply --suggest-initial Pending
dotnet prove tests/histories/bin/Release/net10.0/Specs.dll --suggest --only Broken --suggest-initial Pending
```

The `Apply` report includes these findings:

```text
Invariant  Shipped can only be entered from Paid.
Invariant  Cancelled is terminal.
Invariant  Reaching Shipped requires Pay.
Invariant  Pay is idempotent on reachable states.
```

| Phrase | Meaning |
| --- | --- |
| Invariant | A rule that holds after any sequence of commands from the starting state. |
| `can only be entered from Paid` | Every step into `Shipped` starts in `Paid`. |
| `is terminal` | No command leaves this state. |
| `Reaching Shipped requires Pay` | Every route to `Shipped` includes a `Pay` command. |
| `is idempotent` | Sending the command twice in a row leaves the same state as sending it once. |

For `Broken`, the final step into `Shipped` still starts in `Paid`. But a retry
can move an unpaid order there. Discovery shows the route it found. A route like
this is called a **witness**, a concrete example that proves something can
happen:

```text
Witness  Shipped is reachable without Pay via [Cancel, Retry, Ship].
```

The line "Reaching Shipped requires Pay" is gone from the report for `Broken`,
because it's no longer true.

#### What discovery needs

The method must be static and non-generic, and take a state and a command and
return a state. It needs no proof annotations. These types work:

| Part | Supported types |
| --- | --- |
| State | A CLR enum, an [F# reference discriminated union](../../tests/histories-unions/Orders.fs) whose cases carry no fields, or an [immutable F# record](state-machines.md#record-states). |
| Command | A CLR enum or an F# reference union. Each union case can carry nothing, or one value that is a Boolean, a `uint64`, a CLR enum or an F# reference union without fields. |

For state cases that carry data, commands with several fields, C# unions and
closed C# record hierarchies, write an
[explicit workflow spec](state-machines.md#guards-and-data-carrying-states).

#### Choose the starting state

Choose the actual starting state with `--suggest-initial` when possible. Without
it, discovery picks one and reports its assumption:

| State type | Default start |
| --- | --- |
| Enum | The member named for the value zero. If no member has that value, you must supply `--suggest-initial`. |
| F# union | The first declared case. |
| F# record | The result of the pure function named `initial`. Use `--suggest-initial pendingBob` to select a different function. The report shows the resulting field values. |

#### Which states are reachable?

A state is reachable if some sequence of commands leads to it. Discovery starts
from the initial state and follows every command that changes a reachable state.
That includes commands whose enum value has no name.

For enum and union states it reports:

- named states that can't be reached
- reachable states that are terminal
- states that can only be entered from one other state

**Required commands.** Discovery takes a shortest path to a state and tries to do
without each named command on it. If the state can no longer be reached, that
command is necessary. Otherwise it can show a path that avoids the command.

**Idempotent commands.** A command that never changes a reachable state is left
out of the idempotence list.

A required command only has to be present in the history. That doesn't establish
that the operation it asked for succeeded.

#### Records and identities

For [record states](state-machines.md#record-states), discovery explores complete
records first and then looks for relationships between their fields. It checks:

- which commands are necessary to reach a named field value
- when a Boolean flag is fixed
- when two fields of the same enum, union or `uint64` type must differ

The F# [approval example](../../tests/histories-records/Orders.fs) has a request
with a status, a requester and an approver:

```sh
dotnet build tests/histories-records -c Release
dotnet prove tests/histories-records/bin/Release/net10.0/Specs.dll --suggest --only apply --suggest-specs --suggest-budget 15000
dotnet prove tests/histories-records/bin/Release/net10.0/Specs.dll --suggest --only broken --suggest-budget 15000
```

The first workflow yields `When Status = Approved, Requester <> Approver.` The
person who approves is never the person who asked. The faulty version shows how to
reach an approved request with the same person in both fields:

```text
  Witness  Status = Approved with Requester = Approver via [Submit(Alice), Approve(Alice)].
```

`--suggest-budget 15000` allows 15 seconds of searching. With the default of one
second, a busy machine may report only **Incomplete**.

Review these findings against the policy. Some describe placeholder values in a
particular starting record. The initial state matters too. Starting with
`--suggest-initial pendingBob`, a request that is already pending, approval can
be reached without another submission.

**Any number of users.** With
[symbolic identities](workflow-identities.md#symbolic-identities), users are
`uint64` IDs instead of a short list of names. Discovery can then find
separation of duties (two steps need two different people) across all unsigned
64-bit IDs. A failing example gives each ID a short label and shows the numeric
values.

The next example allows extra time. The solver has to check groups of records
that share the same equality relationships, such as "requester and approver are
the same person."

```sh
dotnet build tests/histories-identities -c Release
dotnet prove tests/histories-identities/bin/Release/net10.0/Specs.dll --suggest --only apply --suggest-specs --suggest-budget 15000
dotnet prove tests/histories-identities/bin/Release/net10.0/Specs.dll --suggest --only broken --suggest-initial start --suggest-budget 30000
```

#### Commands with payloads

Some commands carry a value, such as `Approve(Manager)`. That value is the
payload. For [commands with payloads](state-machines.md#commands-with-payloads),
discovery checks both the case and individual named payloads:

- A requirement for `Approve` permits any role.
- A requirement for `Approve(Manager)` is stronger.
- Idempotence repeats the same payload.
- Unnamed enum values can appear as witnesses and invalidate a proposed rule.

```sh
dotnet build tests/histories-payload -c Release
dotnet prove tests/histories-payload/bin/Release/net10.0/Specs.dll --only apply --suggest --suggest-specs
dotnet prove tests/histories-payload/bin/Release/net10.0/Specs.dll --only broken --suggest
```

The first report includes `Reaching Approved requires Approve(Manager).` In the
faulty version a clerk can approve, and the report shows how:

```text
  Witness  Approved is reachable without Approve(Manager) via [Submit(Invoice), Approve(Clerk)].
```

#### Generate a spec

Add `--suggest-specs` to print [StateMachine](state-machines.md) specs for
selected findings. You can paste them into your code. The
[F# example](../../tests/histories-fsharp/Orders.fs) uses the following command.

```sh
dotnet build tests/histories-fsharp -c Release
dotnet prove tests/histories-fsharp/bin/Release/net10.0/Specs.dll --suggest --only apply --suggest-initial Pending --suggest-specs
```

One of the generated specs, `applyShippedRequiresPay`, checks that payment
precedes shipment. Here it appears alongside the original transition so you can
compile the example on its own.

```csharp
static class Orders
{
    enum Status { Pending, Paid, Shipped, Cancelled, Refunded }
    enum Command { Pay, Ship, Cancel, Refund, Retry }

    static Status Apply(Status state, Command command) => (state, command) switch
    {
        (Status.Pending, Command.Pay) => Status.Paid,
        (Status.Pending, Command.Cancel) => Status.Cancelled,
        (Status.Paid, Command.Ship) => Status.Shipped,
        (Status.Paid, Command.Refund) => Status.Refunded,
        _ => state
    };

    [StateMachine(nameof(Apply), nameof(Status.Pending), nameof(Command.Pay))]
    static bool ApplyShippedRequiresPay(Status value, bool seen) =>
        value != Status.Shipped || seen;
}
```

<div class="fs-alt"></div>

```fsharp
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
let applyShippedRequiresPay (value: Status) (seen: bool) =
    value <> Status.Shipped || seen
```

`seen` is true once a `Pay` command has occurred. Read the rule as "the order
isn't shipped, or a payment was seen."

The printed source is a draft. Before you rely on it:

1. Confirm the initial state and the rule with the person who owns the policy.
2. Copy the accepted specs into the same class or module, with the matching
   annotations. Adjust names or qualification as needed.
3. Rebuild and run without discovery.

Unions with `NoEquality` or `CustomEquality` can still yield workflow facts.
Discovery omits drafts that rely on standard equality for these types. Write a
pattern match to check the case directly.

If two transitions share a name and state type, discovery keeps the facts.
Only edge specs can use the command type to select an overload. State and
seen-flag specs need a distinct transition name. If an initializer and a
state case share the starting name, rename one before requesting drafts.

#### Incomplete searches

If the checker can't finish exploring the workflow at any one of the requested
widths, it withholds workflow claims. When you ask for several widths, only the
findings common to all of them are reported. The
[state machine limits](workflow-invariants.md#how-history-checks-work) and the
per-method discovery budget apply.

### Required permissions

For a Boolean method whose parameters are all Boolean, discovery also checks
which inputs are required for it to return true. The C#
[approval method](../../tests/discovery/Examples.cs) is an example:

```csharp
public static bool CanApprove(bool reviewer, bool ownRequest) => reviewer && !ownRequest;
```

<div class="fs-alt"></div>

```fsharp
let canApprove reviewer ownRequest = reviewer && not ownRequest
```

Discovery checks that approval is possible and finds both postconditions:

```csharp
Contract.Ensures(!Contract.Result<bool>() || reviewer);
Contract.Ensures(!Contract.Result<bool>() || !ownRequest);
```

<div class="fs-alt"></div>

```fsharp no-check reason="Contracts inside canApprove"
Contract.Ensures(not (Contract.Result<bool>()) || reviewer)
Contract.Ensures(not (Contract.Result<bool>()) || not ownRequest)
```

The first one reads "either the answer is no, or this person is a reviewer." So
nobody is approved without being a reviewer.

These conditions describe necessary permissions. A method that always says no
would satisfy them too. To guarantee that an eligible request is approved, add a
separate check for that direction.

### Before you accept a suggestion

#### Safety conditions change what callers owe

Adding a `Requires` moves work to the callers. The solver checks a safety
condition against the modeled failures and successful returns. If the method has
no contract, the prover also checks its direct callers in the same assembly, by
following the original body inline.

It withholds the edit in these cases:

- A caller can't be proved.
- A delegate targets the method.
- Callers can reach it through a virtual or interface method. This includes
  sealed overrides and final interface implementations.

Callers in other assemblies, reflection and dynamically loaded code are outside
this check. Review the intended inputs before you change a public API.

#### Proved suggestions have conditions too

A **proved** suggestion describes the implementation under its existing
assumptions. A postcondition paired with a guard depends on that guard.

Each proposed attribute is checked independently, with repeated `Throws`
attributes checked as a set. A method that allocates memory can lose `NoAlloc`
and still get `Pure` and `NoThrow`. Methods that open an arena object scope are
checked for `NoEscape` instead.

Edits that the solver checked must agree across the requested native widths.

#### Hints when full verification is unavailable

You can skip this section unless you see **Suggested** and want to know where it
came from.

Sometimes discovery can't verify a method completely, for example because it ran
out of time. It then reads the code in a simpler way and prints hints for you to
copy.

The [plain quicksort fixture](../../tests/discovery/QuickSort.cs) swaps two array
elements. Even if checking the partition loop exceeds the budget, discovery can
still suggest these entry checks on `Swap` with nullable checking enabled:

```csharp
Contract.Requires(i >= 0 && i < values.Length);
Contract.Requires(j >= 0 && j < values.Length);
```

<div class="fs-alt"></div>

```fsharp no-check reason="Inside the function that reads both indices"
Contract.Requires(i >= 0 && i < values.Length)
Contract.Requires(j >= 0 && j < values.Length)
```

The fixture itself omits nullable annotations, so its suggestions also include
`Contract.Requires(values != null);`.

For these hints, discovery tracks direct arguments and simple local variables
within a block of compiled instructions. It recognizes:

- array and list indexing, and some slices and copies
- integer division and remainder
- checked signed 32-bit arithmetic
- common range checks

It can suggest result properties for counts, masked integers, clamped values and
new arrays.

A local helper can pass a bound back to its caller, using the caller's parameter
names. The fallback follows at most one call, into a small helper without
branches. Where two paths through the code meet again, it discards values it
doesn't know.

A condition that comes from the declared contract of a called method also stays
**Suggested** if discovery hasn't verified that method. Build with
`CONTRACTS_FULL` to keep those declarations in the DLL.

Hints that are only for copying never supply assumptions to another proof. Review
branches and callers, then rebuild and verify any edits you accept.

#### Which methods are covered

Discovery uses the [inference templates](#inferring-contracts) below. It also
supports simple instance methods, string parameters and preconditions on void
methods. Generated expressions never mention the object the method is called on
(`this`).

It skips generic methods, generated state machines and unsupported proofs. A
generated state machine is the code a compiler produces for a method such as an
`async` one.

## Inferring contracts

Inference tries to find a contract that makes a method prove. Given
`static int Divide(int n) => 100 / n;`, run
`dotnet prove Specs.dll --infer --only Divide`:

```text
FAIL Divide (nint 64): divides by zero at Examples::Divide IL_0003 when n = 0 (0x0)
       Verified suggestion for Examples::Divide(Int32)Int32
         Contract.Requires(n != 0);
         Contract.Ensures(Contract.Result<int>() == 100 / n);
```

The prover reports division by zero at `n = 0`, because the method as written can
fail. For the F# function `let divide (n: int) = 100 / n`, use `--only divide`.
Here is the function with the suggested contracts applied.

```csharp
static int Divide(int n)
{
    Contract.Requires(n != 0);
    Contract.Ensures(Contract.Result<int>() == 100 / n);
    return 100 / n;
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

let divide (n: int) =
    Contract.Requires(n <> 0)
    Contract.Ensures(Contract.Result<int>() = 100 / n)
    100 / n
```

### What has been verified

The solver checks three things:

- At least one input can return successfully.
- The proposed guard rules out every modeled failure.
- The promises hold on every return path, under the guard and any existing
  assumptions.

A method that already proves can receive just a postcondition. For example, a
clamp to `[0, 100]` can get both a lower and an upper result bound.

### Before you accept a guard

Review which inputs the method is meant to handle. You might want to handle zero
in the implementation instead. Inference can't determine that policy. It also
can't guarantee the weakest possible precondition, so the guard may reject an
input that would have been fine.

Then [enable contracts](../specs.md#set-up-contracts), rebuild, and run the
ordinary check on the whole project to check callers too.

### What inference supports

Inference tries a small set of ready-made patterns, called templates.

| | Supported |
| --- | --- |
| Methods | Non-generic static methods. |
| Parameters | Up to four integer or Boolean parameters, including at most one `int[]`, `long[]` or `byte[]`. |
| What it looks for | Array bounds, nonzero divisors, arithmetic limits, simple result expressions and comparisons. |
| Results it describes | Signed 32-bit and 64-bit integers and Booleans. It skips existing `Ensures`. |

Wraparound isn't a failure by default. Use checked arithmetic or
[NoOverflow](integer-overflow.md) to make it one.

A method can end up without a suggestion because its shape is unsupported, a check
was inconclusive, or its preconditions contradict each other.
