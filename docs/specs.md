# Write a spec

A spec is a static Boolean method marked `[Prove]`. It must return true
for every input allowed by `Prove.Assume`. New to specs? The
[tutorial's last step](tutorial/write-a-spec.md) writes one in a few minutes.
The examples below need the project settings in [Set up contracts](#set-up-contracts).

- **Set the input domain.** Use [argument guards](#argument-guards) or [preconditions](#set-up-contracts). Check for [vacuous proofs](#checking-for-vacuous-proofs).
- **Test the spec.** Use [mutation testing](#checking-spec-strength-with-mutations) to find mistakes a passing spec misses or [check which guarantees callers need](#which-guarantees-do-callers-need).
- **Work with existing code.** [Infer contracts](#inferring-contracts) or check [interface contracts](#interface-contracts), [invariants](#object-invariants) and [nullability](#nullable-annotations).
- **Track effects.** Check [ownership](how-to/check-ownership.md), [arena lifetimes](#checking-arena-lifetimes) or [concurrent calls](concurrency.md).

## C# example

Copy [`annotations/Prove.cs`](../annotations/Prove.cs) into the project.

```csharp
using System.Diagnostics.Contracts;

public enum Tier { Basic, Silver, Gold }
public sealed record Order(int Total, Tier Tier);

public static class Pricing
{
    public static int Discount(Order o)
    {
        Contract.Requires(o.Total >= 0);
        Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= o.Total);
        return o.Tier switch { Tier.Gold => o.Total / 5, Tier.Silver => o.Total / 10, _ => 0 };
    }

    [Prove]
    static bool DiscountNeverExceedsTotal(int total, Tier t)
    {
        Prove.Assume(total >= 0);
        return Discount(new Order(total, t)) <= total;
    }

    [ProveFails("breaks the Requires of")]   // the caller forgot the precondition
    static bool NegativeTotal(int total) => Discount(new Order(total, Tier.Gold)) >= 0;
}
```

The parameter type `Order` already requires a non-null order. For a nullable
`Order?`, use `o is not null` before reading `o.Total`.

`o != null` on a record is a null test when the record is sealed (or internal, a closed hierarchy),
has no static constructor, and its equality is the generated one along its whole base chain; with an
`Equals` of its own, `!=` runs that. A member marked `[CompilerGenerated]` is taken
as the compiler's.

## F# example

Copy [`annotations/Prove.fs`](../annotations/Prove.fs) into the project, first in the compile order.

```xml
<Compile Include="Prove.fs" />
<Compile Include="Specs.fs" />
```

```fsharp
module Pricing

open System.Diagnostics.Contracts

type Tier =
    | Basic = 0
    | Silver = 1
    | Gold = 2

type Order = { Total: int; Tier: Tier }

let discount (o: Order) =
    Contract.Requires(o.Total >= 0)
    Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= o.Total)
    match o.Tier with
    | Tier.Gold -> o.Total / 5
    | Tier.Silver -> o.Total / 10
    | _ -> 0

[<Prove>]
let discountNeverExceedsTotal (total: int) (t: Tier) =
    Prove.Assume(total >= 0)
    discount { Total = total; Tier = t } <= total

[<ProveFails("breaks the Requires of")>]
let negativeTotal (total: int) = discount { Total = total; Tier = Tier.Gold } >= 0
```

## Run the check

Build your project in Release mode, then point the [CLI](cli.md) at its DLL.
For a project named `Specs` targeting .NET 10, run these commands in the project directory.

```sh
dotnet build -c Release
dotnet prove bin/Release/net10.0/Specs.dll
```

Both specs report `ok`, for different reasons.

- `DiscountNeverExceedsTotal` (F# `discountNeverExceedsTotal`) proves that the
  discount never exceeds a nonnegative order total.
- `NegativeTotal` (F# `negativeTotal`) allows negative totals. DotNetProve
  finds a call that violates the discount method's precondition. The
  `ProveFails` attribute says to expect that failure, so the test passes.

## Choose a check

You can combine several checks on one method.

| What must hold? | C# | F# |
| --- | --- | --- |
| The spec returns true for every allowed input | `[Prove]` | `[<Prove>]` |
| The method [leaves existing state alone](#checking-purity) | `[Pure]` | `[<Pure>]` |
| The same arguments [give the same result](#checking-determinism) | `[Deterministic]` | `[<Deterministic>]` |
| Two implementations [return the same value](#comparing-two-implementations) | `[EquivalentTo(nameof(Half))]` | `[<EquivalentTo(nameof half)>]` |
| [Only listed exceptions may escape](#allowing-specific-exceptions) | `[Throws(typeof(T))]` | `[<Throws(typeof<T>)>]` |
| [Every allowed input throws the required type](#requiring-an-exception) | `[MustThrow(typeof(T))]` | `[<MustThrow(typeof<T>)>]` |
| [No modeled exception escapes](#checking-for-exceptions) on allowed inputs | `[NoThrow]` | `[<NoThrow>]` |
| Integer calculations [stay in range](#checking-integer-overflow) | `[NoOverflow]` | `[<NoOverflow>]` |
| A caller [respects moves and borrowed returns](#checking-ownership-transfers) | `[CheckOwnership]` | `[<CheckOwnership>]` |
| The method [avoids allocations](#checking-allocations) | `[NoAlloc]` | `[<NoAlloc>]` |

For example, returning a fresh array can pass a purity check and fail an allocation
check. Updating a caller's counter in place can do the reverse.

## Test an expected failure

Use `[ProveFails]` for a spec that should produce a counterexample.
Choose how specific the test should be.

| Reason | What the checker accepts |
| --- | --- |
| Omitted | Any counterexample |
| `"overflows"` | A case-sensitive match in the failure description |
| `"n = 5"` | The displayed assignment `n = 5 (0x5)`, excluding `n = 50` |
| `"skipped: ..."` | A skip for the specified reason |

In `[ProveFails("overflows | returns false")]`, every problem must match
at least one alternative. The checker trims spaces and ignores empty
alternatives. An empty reason never matches. Ordinary text matches exclude
method locations and displayed inputs.

An `unknown` answer fails the test even if another obligation produced
a matching counterexample. See the [worked examples](self-verification.md#what-makes-an-expected-failure-pass).

## Argument guards

You can check a library that uses ordinary .NET guards. The library needs no
proof annotations, package reference or special build flags. For example,
here is the [library used in the cross-assembly test](../tests/ref-base/PathNames.cs).

```csharp
public static bool SameInitial(string source, string destination)
{
    ArgumentException.ThrowIfNullOrEmpty(source);
    ArgumentException.ThrowIfNullOrEmpty(destination);
    return source[0] == destination[0];
}
```

DotNetProve discovers this method in the compiled library and uses its two
preconditions to prove that both strings have a first character. A developer
who wants to check a caller can put a spec in a [separate project](../tests/reference/Specs.cs).

```csharp
[Prove]
static void ValidNames(string? source, string? destination)
{
    if (!string.IsNullOrEmpty(source) && !string.IsNullOrEmpty(destination))
        PathNames.SameInitial(source, destination);
}
```

Build the specs with a reference to the library. Run `dotnet prove Specs.dll`
with the library DLL beside it, or pass `--ref path/to/Library.dll`. Use the
implementation DLL because the guards live in the method body. A call such
as `PathNames.SameInitial("source", "")` fails the check for `destination`.
Only callers reached by a proof are checked. To let callers rely on a property
of the return value, state it with `Contract.Ensures`.

Consecutive guards at method entry become preconditions when each checks a
parameter directly and the parameter name is a literal or null. Conditional
guards and guards on computed values must be proved safe where they run.

| Guard | Caller must establish |
| --- | --- |
| `ArgumentNullException.ThrowIfNull(x)` (object overload) | `x is not null` |
| `ArgumentException.ThrowIfNullOrEmpty(s)` | `!string.IsNullOrEmpty(s)` |
| `ArgumentOutOfRangeException.ThrowIfNegative(n)` | `n >= 0` |
| `ArgumentOutOfRangeException.ThrowIfZero(n)` | `n != 0` |

The numeric guards support signed and unsigned 8-, 16-, 32-, 64-bit and native integers.

## Set up contracts

DotNetProve also checks methods with contracts in the assembly. `Contract.Requires`
states what callers must supply. `Contract.Ensures` states what the method promises in return.
At each call reached during a proof, the caller must establish the callee's
preconditions and can use its postconditions. If the callee requires
`n >= 2`, the caller can use an existing fact, handle `n < 2` before calling,
or declare the same requirement. That last choice passes the obligation
to the next caller. Proving the callee alone does not check every caller
in the codebase.

The examples assume [nullable checking](#nullable-annotations) is enabled
in both C# and F#. Import `System.Diagnostics.Contracts` and check that
your proof project's `PropertyGroup` includes these settings. Without
`CONTRACTS_FULL`, the compiler omits the contract calls.

```xml
<Nullable>enable</Nullable>
<DefineConstants>$(DefineConstants);CONTRACTS_FULL</DefineConstants>
```

### Combining explicit contracts with runtime guards

If you want to state a precondition explicitly, put it before the guard.

```csharp
Contract.Requires(!string.IsNullOrEmpty(path));
ArgumentException.ThrowIfNullOrEmpty(path);
```

Define `CONTRACTS_FULL` only for the build DotNetProve reads. The checker
verifies that the stated precondition makes the guard succeed. For example,
`Contract.Requires(path != null)` lets an empty string reach the guard and
produces a counterexample. The ordinary build keeps the guard. Test exception
types, parameter names and validation order there. The generic overload
`Contract.Requires<TException>` needs the Code Contracts rewriter on modern
.NET even when `CONTRACTS_FULL` is off.

## Checking decision tables

Suppose only reviewers can approve requests, and nobody can approve their own.
Declare each row independently so the prover can find overlapping conditions.
Use the matching [C#](../annotations/Prove.cs) or [F#](../annotations/Prove.fs)
annotations and the usual [build and check commands](#run-the-check).

```csharp
static class Decisions
{
    static bool CanApprove(bool reviewer, bool ownRequest) => ownRequest ? false : reviewer;

    [DecisionTable]
    static bool Approval(bool reviewer, bool ownRequest)
    {
        Prove.Rule("not a reviewer", !reviewer);
        Prove.Rule("own request", reviewer && ownRequest);
        Prove.Rule("approve", reviewer && !ownRequest);
        return CanApprove(reviewer, ownRequest) == (reviewer && !ownRequest);
    }
}
```

```fsharp
module Decisions

type Role = Employee | Manager | Admin

let canApprove role ownRequest =
    match role with
    | Employee -> false
    | Manager | Admin -> not ownRequest

[<DecisionTable>]
let approval role ownRequest =
    let reviewer = match role with Employee -> false | _ -> true
    Prove.Rule("not a reviewer", not reviewer)
    Prove.Rule("own request", reviewer && ownRequest)
    Prove.Rule("approve", reviewer && not ownRequest)
    canApprove role ownRequest = (reviewer && not ownRequest)
```

The table checks that exactly one row matches each allowed input. A Boolean
result also has to be true for every such input. Use a `void` method or a
`unit` result to check just the table. A complete table can still encode
the wrong policy, so compare the implementation against an independent rule.

| Change | What the prover reports |
| --- | --- |
| Remove the own-request row | No rule matches a reviewer handling their own request. |
| Allow every reviewer in the approve row | Both the own-request and approve rows match that input. |
| Always allow admins in the F# implementation | The Boolean check fails for `Admin` with `ownRequest = true`. |

After the universal checks pass, the prover looks for an allowed input for
each row across all input alias cases. An impossible row fails with `PROVE008`.
An inconclusive reachability query skips the check with `PROVE009`. If a
gap or overlap fails first, fix it and rerun to check reachability.

Use a pure, static, non-generic spec. Put any justified `Prove.Assume` calls
at the start. Each `Prove.Rule` call in the compiled method defines one row
with a distinct, nonempty string literal as its name. A surrounding branch
adds its guard to the predicate. Use independent calls to expose overlaps
that an `else` would mask. Unnamed CLR enum values are possible inputs.
In F#, parenthesize equality predicates such as `Prove.Rule("same", (a = b))`.

Call `Prove.Rule` directly in the spec, outside loops. Helpers may compute
predicates inline. The prover skips tables that depend on a callee contract
or loop summary because the summary may admit a match that cannot occur
in the implementation. It also skips tables that call an opaque helper.
Separate row queries could choose different results for the same input.
Use a concrete helper to check row reachability.
See the [C#](../tests/decisions/Specs.cs) and
[F#](../tests/decisions-fsharp/Specs.fs) checks for working and faulty examples.

## Discovering contracts

Run `dotnet prove Specs.dll --suggest` or **DotNetProve: Discover Contracts** in VS Code. No annotations are required. The CLI leaves the source untouched. In VS Code, click **Review** above the method to copy a suggestion or verify an edit in a private build. Applied changes stay unsaved.

Discovery checks which modeled exceptions can escape on the existing input
domain. Run `dotnet prove Specs.dll --suggest --only Divide --widths 32,64`
on an unannotated method to look for [`Throws`](#allowing-specific-exceptions)
or [`NoThrow`](#checking-for-exceptions).

| Method body | Exception suggestion |
|---|---|
| `n == 0 ? 0 : 100 / n` | `NoThrow` |
| `100 / n` | `Throws` for `DivideByZeroException` |
| `x / y` | `Throws` for both `DivideByZeroException` and `OverflowException` |
| `y == 0 ? 0 : x / y` | `Throws` for `OverflowException` because the minimum integer divided by −1 overflows |

Discovery executes recognized argument guards when looking for exception
types. It combines the types across requested widths into one declaration.
Keep the whole list together. A list limits which exceptions may escape.
It makes no promise that the method throws on every input.

A suggested precondition is a separate choice. For `100 / n`, requiring
`n != 0` changes the input domain. Compile any accepted guard and run
discovery again before considering `NoThrow`. A proposed guard or a suggested
annotation on a helper cannot supply a missing assumption. Discovery
withholds a list when a proof relies on a separate callee contract or leaves
a requested width unresolved.

Discovery reads nullability metadata from the assembly. With nullable reference types enabled, `GetItem(int[] items, int index) => items[index]` only needs an index check. For `int[]?`, `[AllowNull] int[]` or an array with unknown nullability, the guard must also protect the read of `Length`.

```csharp
Contract.Requires(items != null && index >= 0 && index < items.Length);
```

Discovery skips standalone null checks by default. To include them, run `dotnet prove Specs.dll --suggest --suggest-null-checks` or enable `dotnetProve.suggestNullChecks` in VS Code. Both modes keep null guards that other conditions need. The setting leaves verification and `--infer` unchanged.

Discovery can compare two signed integer inputs of the same width, relate a Boolean result to a comparison, bound an integer result by an input or length, and combine a start and count into a slice condition. For the [Window fixture](../tests/discovery/Examples.cs), which returns `text.Substring(start, count).Length`, it finds

```csharp
Contract.Requires(start >= 0 && count >= 0 && count <= text.Length - start);
Contract.Ensures(Contract.Result<int>() == count);
```

The subtraction keeps the check safe even if adding the two arguments would overflow. An empty window at the end is allowed. The guarantee depends on the input restriction, so review and verify both lines together.

### Discovering business invariants

Use `--suggest` on a compiled workflow to find rules that the implementation
already enforces. The prover recognizes static, non-generic methods of the
form `State × Command → State`. Each type can be a CLR enum or an
[F# reference discriminated union](../tests/histories-unions/Orders.fs)
with fieldless state cases. States can also be [immutable F# records](proofs.md#record-states).
Command cases can carry one Boolean, `uint64`, CLR
enum or fieldless F# reference union. The method needs no proof annotations.
For data-carrying state cases, multiple command fields, C# unions and closed C# record
hierarchies, write an [explicit workflow spec](proofs.md#guards-and-data-carrying-states).
Choose the actual starting state with `--suggest-initial` when possible.
Discovery otherwise reports its assumption and starts at the named zero
enum value or the first declared union case. If the enum has no named
zero, supply `--suggest-initial`. For records, discovery calls the pure
initializer named `initial` by default. Use `--suggest-initial pendingBob`
to select a different function. The report shows the resulting field values.

Try the [C# order workflow](../tests/histories/Orders.cs) from the repository root.

```sh
dotnet build tests/histories -c Release
dotnet prove tests/histories/bin/Release/net10.0/Specs.dll --suggest --only Apply --suggest-initial Pending
dotnet prove tests/histories/bin/Release/net10.0/Specs.dll --suggest --only Broken --suggest-initial Pending
```

The `Apply` report includes these findings.

```text
Invariant  Shipped can only be entered from Paid.
Invariant  Cancelled is terminal.
Invariant  Reaching Shipped requires Pay.
Invariant  Pay is idempotent on reachable states.
```

For `Broken`, the final step into `Shipped` still starts in `Paid`. But a
retry can move an unpaid order there. Discovery shows a concrete alternative.

```text
Witness  Shipped is reachable without Pay via [Cancel, Retry, Ship].
```

#### Which states are reachable?

Discovery explores every state-changing edge from reachable states, including
edges taken by unnamed commands. For enum and union states it reports
unreachable named states, reachable
terminal states and unique predecessors for entries into a state. It tries
removing each named command from a shortest path. If the destination becomes
unreachable, that command is necessary. Otherwise it can show a path that
avoids it. An idempotent command leaves the same state after one or two
successive applications. Commands that never change a reachable state are
omitted from the idempotence list. A command being present does not establish
that its requested operation succeeded.

#### Records and identities

For [record states](proofs.md#record-states), discovery explores complete
records before looking for relationships between their fields. It checks
which commands are necessary to reach a named field value, when a Boolean
flag is fixed, and when two fields of the same enum, union or `uint64` type
must differ. Review these findings against the policy. Some describe placeholder
values in a particular starting record.

```sh
dotnet build tests/histories-records -c Release
dotnet prove tests/histories-records/bin/Release/net10.0/Specs.dll --suggest --only apply --suggest-specs
dotnet prove tests/histories-records/bin/Release/net10.0/Specs.dll --suggest --only broken
```

The first workflow yields `When Status = Approved, Requester <> Approver.`
The faulty version shows how to reach an approved request with the same
person in both fields. Starting with `--suggest-initial pendingBob` also
illustrates why the initial state matters. A pending request can reach
approval without another submission.

For [symbolic identities](proofs.md#symbolic-identities), discovery can find
separation of duties across all unsigned 64-bit IDs. A failing example gives
each ID a short label and shows the numeric values. The example below allows
extra time for the solver to check the groups of records that share the
same equality relationships.

```sh
dotnet build tests/histories-identities -c Release
dotnet prove tests/histories-identities/bin/Release/net10.0/Specs.dll --suggest --only apply --suggest-specs --suggest-budget 15000
dotnet prove tests/histories-identities/bin/Release/net10.0/Specs.dll --suggest --only broken --suggest-initial start --suggest-budget 30000
```

#### Commands with payloads

For [commands with payloads](proofs.md#commands-with-payloads), discovery
checks both the case and individual named payloads. A requirement for
`Approve` permits any role. A requirement for `Approve(Manager)` is stronger.
Idempotence repeats the same payload. Unnamed enum values can appear as
witnesses and invalidate a proposed rule.

```sh
dotnet build tests/histories-payload -c Release
dotnet prove tests/histories-payload/bin/Release/net10.0/Specs.dll --only apply --suggest --suggest-specs
dotnet prove tests/histories-payload/bin/Release/net10.0/Specs.dll --only broken --suggest
```

#### Generate a spec

Use `--suggest-specs` to print [StateMachine](proofs.md#order-state-machines)
specs for selected findings. The [F# example](../tests/histories-fsharp/Orders.fs)
uses the following command.

```sh
dotnet build tests/histories-fsharp -c Release
dotnet prove tests/histories-fsharp/bin/Release/net10.0/Specs.dll --suggest --only apply --suggest-initial Pending --suggest-specs
```

The generated spec checks that payment precedes shipment. Here it appears
alongside the original transition so you can compile the example on its own.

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

Confirm the initial state and rule with the policy owner. Copy accepted specs
into the same class or module with the matching annotations, adjust names or
qualification as needed, rebuild and run without discovery. The printed source
is a draft. Unions with `NoEquality` or `CustomEquality` can still yield
workflow facts. Discovery omits drafts that rely on standard equality for
these types. Write a pattern match to check the case directly.

#### Incomplete searches and permissions

The checker withholds workflow claims if it cannot finish exploring
the graph at any requested width. Only common findings survive a multi-width
run. The [state machine limits](proofs.md#how-history-checks-work) and the
per-method discovery budget apply.

Discovery also checks which Boolean inputs are required for a Boolean method
to return true when all its parameters are Boolean. For example, the C#
[approval method](../tests/discovery/Examples.cs) returns
`reviewer && !ownRequest`. Discovery checks that approval is possible and
finds both postconditions.

```csharp
Contract.Ensures(!Contract.Result<bool>() || reviewer);
Contract.Ensures(!Contract.Result<bool>() || !ownRequest);
```

These conditions describe necessary permissions. To guarantee that an
eligible request is approved, add a separate check for that direction.

### Reading a discovery result

| Label | Meaning |
| --- | --- |
| **Proved** | The implementation meets the guarantee under the stated assumptions and requested widths. |
| **Safety condition** | The solver checked a candidate input restriction. Review the intended domain and any external callers. A following conditional guarantee depends on the restriction. |
| **Suggested** | A possible precondition or postcondition needs review. It can miss a branch guard, exclude valid inputs or overstate a result. Copy and review it manually. |
| **Required for proof** | Review a loop or recursive call for an inductive proof. The message gives guidance without generating an invariant or measure. |
| **Refuted** | The prover found a counterexample to the named execution or caller. This does not establish that a proposed fix works. |
| **Incomplete** | The method used its discovery budget. Remaining obligations are unknown. |

For example, the [plain quicksort fixture](../tests/discovery/QuickSort.cs) swaps two array elements.
Even if checking the partition loop exceeds the budget, discovery can still
suggest these entry checks on `Swap` with nullable checking enabled.

```csharp
Contract.Requires(i >= 0 && i < values.Length);
Contract.Requires(j >= 0 && j < values.Length);
```

The fixture itself omits nullable annotations, so its suggestions also
include `Contract.Requires(values != null);`.

When full verification is unavailable, discovery tracks direct arguments and simple locals within a block of compiled instructions. It recognizes array and list indexing, some slices and copies, integer division and remainder, checked signed 32-bit arithmetic, and common range checks. It can suggest result properties for counts, masked integers, clamped values and new arrays. A local helper can pass a bound back to its caller, using the caller's parameter names. This fallback follows at most one call into a small straight-line helper. It discards unknown values at control-flow joins.

A condition inferred from a callee's declared contract also stays **Suggested** when discovery has not verified that dependency. Build with `CONTRACTS_FULL` to retain those declarations. Copy-only hints never supply assumptions to another proof. Review branches and callers, then rebuild and verify any accepted edits.

A safety condition changes what callers owe. The solver checks it against the modeled failures and successful returns. For an uncontracted method the prover checks direct callers in the same assembly by inlining the original body. It withholds the solver-checked edit if a caller cannot be proved, a delegate targets the method, or callers can use a virtual or interface slot. This includes sealed overrides and final interface implementations. Callers in other assemblies, reflection and dynamically loaded code are outside this check. Review the intended domain before changing a public API.

A **proved** suggestion describes the implementation under its existing assumptions. A postcondition paired with a guard depends on that guard. Each proposed attribute is checked independently, with repeated `Throws` attributes checked as a set. An allocation can rule out `NoAlloc` while preserving `Pure` and `NoThrow`. Methods opening an arena object scope are checked for `NoEscape` instead. Solver-checked edits must agree across the requested native widths.

Discovery uses the [inference templates](#inferring-contracts) below and also supports simple instance methods, string parameters and preconditions on void methods. The receiver is excluded from generated expressions. It skips generic methods, generated state machines and unsupported proofs. A missing suggestion says nothing about whether a promise holds. Existing checks can still fail. A failed trial on an unannotated method never becomes a passing proof or a build error.

## Inferring contracts

Given `static int Divide(int n) => 100 / n;`, run
`dotnet prove Specs.dll --infer --only Divide`. The prover reports division by
zero at `n = 0` and suggests these two lines for the start of the method body.

```csharp
Contract.Requires(n != 0);
Contract.Ensures(Contract.Result<int>() == 100 / n);
```

For the F# function `let divide (n: int) = 100 / n`, use `--only divide`.
Here is the function with the suggestions applied.

```fsharp
open System.Diagnostics.Contracts

let divide (n: int) =
    Contract.Requires(n <> 0)
    Contract.Ensures(Contract.Result<int>() = 100 / n)
    100 / n
```

The solver checks that at least one input can return successfully, that the
proposed guard rules out every modeled failure, and that the promises hold on
every return path under the guard and existing assumptions. A method that
already proves can receive just a postcondition. For example, a clamp to
`[0, 100]` can get both a lower and an upper result bound.

Review the intended input domain before accepting a guard. You might want
to handle zero in the implementation. Inference cannot determine that policy
or guarantee the weakest possible precondition. [Enable contracts](#set-up-contracts),
rebuild, and run the ordinary check on the whole project to check callers too.

Inference uses a small set of templates for non-generic static methods with
up to four integer or Boolean parameters, including at most one `int[]`,
`long[]` or `byte[]`. It looks for array bounds, nonzero divisors, arithmetic
limits, simple result expressions and comparisons. Result suggestions cover
signed 32-bit and 64-bit integers and Booleans and skip existing `Ensures`.
Use checked arithmetic or [NoOverflow](#checking-integer-overflow) to make
wraparound a failure. Unsupported cases, inconclusive checks and contradictory
preconditions can all leave a method without a suggestion.

## Checking for vacuous proofs

A proof can pass for the wrong reason if its preconditions rule out every input.
DotNetProve checks for this automatically in C# and F#.

```csharp
static int Next(int n)
{
    Contract.Requires(n > 100);
    Contract.Requires(n < 50);
    Contract.Ensures(Contract.Result<int>() > n);
    return n + 1;
}
```

No integer satisfies both requirements. DotNetProve reports `PROVE004` at
`Contract.Requires(n < 50)`. Changing the upper bound to `n < 150` admits inputs from 101 through
149 and proves the postcondition. An empty input set supplies no counterexample
for `[ProveFails]`.

Two warnings help you review an otherwise successful proof.

- `PROVE005` flags a later condition that earlier ones already imply. For example,
  after `n > 100`, adding `n > 0` rules out no more inputs.
- `PROVE006` flags an assertion that no allowed input can reach. For example,
  after `n > 100`, the check in `if (n <= 100) Contract.Assert(false);` never runs.

These checks cover the method's entry contracts, leading `Prove.Assume` and
`Contract.Assume` calls, and `Contract.Assert` and `Debug.Assert` calls in the
compiled method. The compiler may inline a helper's conditions or remove a
debug assertion entirely. A later assumption in the body can affect which
assertions are reachable. It does not restrict entry.

The prover checks each native width separately. One allowed input, including
one where two arguments refer to the same array, suffices to show reachability.
If the solver cannot establish whether any input is allowed, the proof is
[skipped](cli.md#build-diagnostics). A counterexample takes priority over these checks.

## Which assumptions does a proof trust?

An `Assume` tells DotNetProve to consider only the executions where a
condition is true. It runs no check in your program. `Prove.Assume` and
`Contract.Assume` work the same way.

In a spec, that is how you say which inputs the claim is about. In a helper,
the same call can hide an input that breaks the claim.

```csharp
static class Scores
{
    static int Trusted(int score)
    {
        Contract.Assume(score >= 0);
        return score;
    }

    [Prove]
    static bool Hidden(int score) => Trusted(score) >= 0;

    [Prove]
    static bool Stated(int score)
    {
        Prove.Assume(score >= 0);
        return Trusted(score) >= 0;
    }
}
```

`Hidden` reads as a claim about every score. It is false for `-1`, since
`Trusted(-1)` returns `-1`. DotNetProve never looks at `-1`, because the
`Assume` inside `Trusted` rules it out. The report says so.

```text
ok   Hidden (nint 64): proved (conditional on the Assume in Scores::Trusted IL_0007)
ok   Stated (nint 64): proved
```

**Conditional** means the claim holds if the named assumption is true.
DotNetProve did not check that part. `IL_0007` is the position of the call in
the compiled method. The [JSON report](cli.md#json-reports) gives the source line.

`Stated` has no condition. Its own body says that the claim covers scores from
zero up, and that already implies the `Assume` in `Trusted`.

### Remove a condition

- State the restriction in the spec's own body, as `Stated` does, if the claim
  is only meant for those inputs.
- Replace the helper's `Assume` with `Contract.Requires`. DotNetProve then
  checks every caller.
- Check the value at run time and handle the bad case.

To make a build fail while any proof is conditional, add
[`--require-unconditional`](cli.md#options).

```sh
dotnet prove bin/proof/Specs.dll --require-unconditional
```

`Hidden` then fails with `requires an unconditional proof` and the exit code is 1.

### Where the call is matters

A Boolean spec is a `[Prove]` method that returns `bool`. The contract block is
the group of `Contract.Requires` and `Contract.Ensures` calls at the start of a method.

| Where the `Assume` is | What it does |
| --- | --- |
| Anywhere in a Boolean spec's own body | States which inputs the claim covers. |
| At the start of another checked method, such as `[NoThrow]` | States which inputs that check covers. |
| Inside a contract block | Each caller must establish it, as with `Requires`. |
| After a contract block | Trusted. Proofs that use the contract are conditional too. |
| In a helper, lambda or callback | Trusted, unless DotNetProve can show it holds at each call. |

A counterexample already satisfies every assumption on its path. A failed
check never depends on a trusted `Assume`.

### Special cases

- **Contradictory assumptions.** If no execution can satisfy a trusted
  `Assume`, any claim about the code after it proves. DotNetProve warns with `PROVE011`.
- **F# inlining.** A Release build can copy a small helper into the spec. The
  helper's `Assume` is still trusted, and the report adds `inlined from a helper`.
  DotNetProve compares the compiled code with the source file to tell the two apart.
- **F# source not found.** Without the PDB and the exact source that was compiled,
  an `Assume` or a precondition is reported as `possibly inlined from a helper` if any F#
  helper with the same kind of call could have been copied there. Run the check where you
  built the project, or mark those helpers with
  `[<MethodImpl(MethodImplOptions.NoInlining)>]`.
- **F# source that doesn't settle it.** A clause counts as the spec's own if its line
  writes out the type, as in `Contract.Requires`. If the line only names some other
  type's `Requires` or `Assume`, a copied one can't be told apart. It is reported as
  `possibly inlined from a helper` too. The same goes for a helper's `raise` before
  the spec's own `Requires`.
- **F# copies inside an `Assume`.** In `Prove.Assume(small score < 100)`, a copied
  `small` with its own `Assume` cannot be told apart from the outer call. Both are
  reported as inlined. Call the helper on a line of its own, or use `NoInlining`.
- **A spec used through its contract.** Callers cannot see an `Assume` in that
  spec's body. They become conditional even though the spec itself is `proved`.
- **No answer from the solver.** DotNetProve spends up to 10 seconds on each
  question about an assumption. Without an answer the assumption stays trusted.

The [C#](../tests/assumptions/Specs.cs) and [F#](../tests/assumptions-fsharp/Specs.fs)
tests cover each case.

## Trusting a contract for outside code

DotNetProve reads compiled .NET code. It can't read a remote service, native
code or some framework methods, so a spec that reaches one is skipped.

A **trusted contract** says what such a method needs and what it returns.
DotNetProve then uses the contract at each call and never looks at the method.

```csharp
static class ExternalScoring
{
    // Too complex to prove. Imagine a remote call.
    public static int Calculate(int customer) => (int)(Math.Sin(customer) * 100);
}

static class TrustedContracts
{
    [AssumeContract("ExternalScoring::Calculate")]
    static int Scoring(int customer)
    {
        Contract.Requires(customer > 0);
        Contract.Ensures(Contract.Result<int>() >= 0);
        Contract.Ensures(Contract.Result<int>() <= 100);
        return 0;
    }
}

static class Checks
{
    [Prove]
    static bool InRange(int customer)
    {
        Prove.Assume(customer > 0);
        return ExternalScoring.Calculate(customer) <= 100;
    }

    [Prove]
    static bool AnyCustomer(int customer) => ExternalScoring.Calculate(customer) <= 100;
}
```

The attribute names the real method. `Scoring` has the same parameters and
result, and its `Requires` and `Ensures` are the contract. The specs call the
real method as usual.

```text
ok   Scoring (nint 64): proved (the contract is possible, ExternalScoring::Calculate(Int32)Int32 is not checked)
ok   InRange (nint 64): proved (conditional on the trusted contract TrustedContracts::Scoring for ExternalScoring::Calculate(Int32)Int32)
FAIL AnyCustomer (nint 64): breaks the Requires of TrustedContracts::Scoring at Checks::AnyCustomer IL_0001 when customer = 0 (0x0) (conditional on the trusted contract TrustedContracts::Scoring for ExternalScoring::Calculate(Int32)Int32)
```

- `InRange` is **conditional**. It holds if the real method keeps the contract.
- `AnyCustomer` fails, since the contract needs a positive customer.
- `Scoring` itself is proved, which only shows that the contract is possible.

Here the contract is wrong: the real method returns a negative number for some
customers. DotNetProve can't tell you that. Test the real method against the
contract, or check its result at run time.

The same contract in F#:

```fsharp
open System.Diagnostics.Contracts

[<AssumeContract("ExternalScoring::calculate")>]
let scoring (customer: int) : int =
    Contract.Requires((customer > 0))
    Contract.Ensures((Contract.Result<int>() >= 0))
    Contract.Ensures((Contract.Result<int>() <= 100))
    0
```

### Why the contract has a body

A contract such as "greater than 5 and less than 3" can't be met by any
result. Trusting it would let you prove anything. The body prevents that by
giving one result that meets the `Ensures` for every input the `Requires`
allows. If the body doesn't, the contract fails, and so does every spec that
uses it.

Callers never see the value the body returns. They know only the `Ensures`.

### When the same input gives the same result

Two calls can return different results, even for equal arguments. Add
`OpaqueDeterministic` if the real method always gives the same answer:

```csharp
static class Rates
{
    public static int Rate(int region) => (int)Math.Tan(region);

    [AssumeContract("Rates::Rate"), OpaqueDeterministic]
    static int TrustedRate(int region)
    {
        Contract.Ensures(Contract.Result<int>() >= 1);
        return 1;
    }

    [Prove]
    static bool SameRate(int region) => Rate(region) == Rate(region);
}
```

### Rules for trusted contracts

- **Names.** Use the compiled name, `Type::Method`. Add the namespace if there
  is one. A nested type or F# submodule uses `/`, as in
  `Orders/External::score`. A property is its getter, such as
  `System.Environment::get_ProcessorCount`. The parameters and result select
  the overload.
- **Methods.** The real method must be static and not generic. Parameters and
  the result must be strings, `bool`, `char`, integers or enums.
- **What else is trusted.** The method is taken to return normally and change
  nothing the spec can see. In a [`NoThrow`](#checking-for-exceptions),
  `NoAlloc` or `NoOverflow` method, the contract needs the same attribute.
  `Throws` and `MustThrow` aren't accepted.
- **One contract per method.** With two, every spec that calls it is skipped.
- **Assumptions.** The body can't rely on an `Assume`, even one in a helper. It
  would leave out the inputs where the contract is impossible. State the
  restriction as a `Requires` instead.
- **Callbacks.** You can't pass the real method as a callback, as in
  `values.All(External.IsValid)`. A spec that does is skipped.
- **`CONTRACTS_FULL`.** Without it the compiler removes the clauses, and specs
  that use the contract are skipped. See [how to set it](#set-up-contracts).
- **F# inlining.** A Release build copies a small F# function into its callers,
  so there is no call left to match. Put
  `[<MethodImpl(MethodImplOptions.NoInlining)>]` on a target in your own code.
- **Workflows.** `StateMachine` and `Reachable` specs can't use one yet.
- **Mutations.** Specs that use a trusted contract are not used as evidence.

Use [`--require-unconditional`](cli.md) to fail any proof that relies on a
trusted contract.

## F# compiler and type rules

- **Nullability.** The prover treats ordinary F# record, union and class parameters
  as non-null. With nullable checking enabled, `int[]` also requires a non-null
  array. Use `int[] | null` when null is allowed. Without nullable annotations,
  arrays and `[<AllowNullLiteral>]` classes may be null. See also
  [array element nullability](proofs.md#invoice-lines-as-records).
- **`Prove` is in the global namespace** in `annotations/Prove.fs`. The prover finds `Prove.Assume` by
  that name, so the type can't sit inside a module or namespace.
- **`Prove.Assume` is `[<MethodImpl(MethodImplOptions.NoInlining)>]`.** fsc inlines an empty method,
  and then the call the prover looks for is gone.
- **Small helpers with contracts.** A Release build can copy a small helper into its caller. A
  copied `Contract.Requires` or leading guard such as `ThrowIfNegative` stays the caller's to establish:

  ```fsharp
  open System.Diagnostics.Contracts

  let positive (n: int) =
      Contract.Requires((n > 0))
      n

  [<Prove>]
  let anyNumber n = positive n > 0
  ```

  ```text
  FAIL anyNumber (nint 64): breaks a Requires inlined from a helper at Orders::anyNumber IL_0004 when n = 0 (0x0)
  ```

  State `Contract.Requires((n > 0))` in the spec if the claim only covers positive numbers.
  A copied `Contract.Ensures` adds nothing to the caller's contract.
  DotNetProve finds copies by reading the compiled source, as it does for
  [a copied `Assume`](#special-cases).
- **Contract helpers: `inline`, in a project of their own.** If you wrap `Contract.Requires`
  (`let inline requires c = Contract.Requires c`), keep it `inline`, so the `Contract` call lands in
  the caller, where `CONTRACTS_FULL` decides whether it stays. `requires (n > 0)` then counts as the
  caller's own precondition, because the wrapper only passes the condition on. Put the helpers in a
  separate library:
  the helper is still compiled as a method with a `Requires` of its own, and in the specs assembly
  the prover would try to prove it. Give each wrapper a name that nothing else in the program uses,
  and call it as `requires (condition)`. Otherwise the proof can become
  [conditional](#special-cases) on that precondition.

### F# classes and records

- **Classes and invariants** work with F# primary and explicit constructors.
  In [Account.fs](../tests/fsharp/Account.fs), `type Account(limit: int)` starts with
  `do Contract.Requires(limit >= 0)`. The prover runs the compiler's direct argument
  copies into fields of the new object once on entry. Postconditions see any changes
  the body made. Put computed field initializers after the contract block. Inside `Contract.Ensures(...)` write `((a = b))`: F# reads `f(a = b)` as a named
  argument `a`.
- **Records with an invariant** use a private representation and a checked creator
  ([`tests/fsharp/Records.fs`](../tests/fsharp/Records.fs)):

  ```fsharp
  open System.Diagnostics.Contracts

  type Range =
      private { lo: int; hi: int }
      [<ContractInvariantMethod>]
      member private r.ObjectInvariant() = Contract.Invariant(r.lo <= r.hi)
      static member Create(lo: int, hi: int) =
          Contract.Requires(lo <= hi)
          { lo = lo; hi = hi }
  ```

  A record F# code returns through a contract is taken as not null, the same rule as F# inputs, so
  `Create` needs no `Ensures` for that. The method is checked for it: one that returns
  `Unchecked.defaultof<Range>` is reported. A public record (`{ Lo: int; Hi: int }`) can't keep an invariant:
  anyone can write `{ Lo = 1; Hi = 0 }`.

### F# union cases

- **Unions work.** Each case is a class of a closed hierarchy, so a `match` is proved case by case,
  with the case's fields as inputs:

  ```fsharp
  type Shape =
      | Square of side: int
      | Rect of w: int * h: int

  let area s = match s with Square a -> a * a | Rect (w, h) -> w * h

  [<ProveFails("returns false")>]          // a big Rect overflows w * h
  let anyAreaNonNegative (s: Shape) =
      match s with
      | Square a -> Prove.Assume(a >= 0 && a <= 46340)
      | Rect (w, h) -> Prove.Assume(w >= 0 && h >= 0)
      area s >= 0
  ```

  A union can have an invariant (`[<ContractInvariantMethod>]`, matching on `this`) when its cases
  are private (`type Temp = private | ...`): a case is checked where it is made (`Kelvin k`), and an
  input or `this` comes with it, as one of the cases
  ([`tests/fsharp/Unions.fs`](../tests/fsharp/Unions.fs)). With public cases any code, proved or not,
  can make `Kelvin -5`: each `NewX` is reported as breaking the invariant, and nothing takes it on
  trust ([`tests/broken-fsharp/Records.fs`](../tests/broken-fsharp/Records.fs)). A field-less case
  that breaks it makes every spec that reaches the union skipped. A lambda, closure or method made into
  a function that makes a case is proved on its own, as any code may call it; a function made of
  `NewX` itself (`let make : int -> Temp = Kelvin`) is reported. C#'s lambdas and local functions
  that capture values, and iterators and async methods, are reported skipped when they make such an
  object: alone their bodies would take what the method knew as anything, so call a factory with a
  contract from them. A static constructor that makes one is proved, as is any virtual method
  (explicit interface implementations too). (F# often compiles a closure that captures into one method
  taking the captured values first, which is then proved as any method.) A `[<Struct>]` union's invariant is neither checked nor
  taken on trust: `default` makes a case no code checked. An assembly the cases' assembly names in `[InternalsVisibleTo]` can make cases too, and
  only the specs assembly's code is proved: with any such friend, the invariant is never taken on trust.

  Objects made without a constructor (`RuntimeHelpers.GetUninitializedObject`, serializers that
  set readonly fields by reflection), and objects seen before their constructor finished (one that
  passes `this` out before it sets a readonly field), are outside what is checked: an invariant, a
  readonly field's value and a singleton case all assume every object came from a `new` that
  returned. For that, a private method that runs on a finished object (a lambda's body on the
  type, a method made into a function, an explicit interface implementation) takes `this`'s
  invariant on trust only when `this` doesn't leave the type's constructors: they don't store it
  (in any field, a static, an array or a local), pass it to any method or capture it in a delegate,
  call a virtual method or another assembly's code on it, or return it from a helper they call.

The F# compiler honours `[Conditional]` as C# does, so a contract compiles to the same IL in both
languages and the prover reads them the same way.

## Checking purity

Use `System.Diagnostics.Contracts.PureAttribute` to check that a method leaves pre-existing
state alone. Define `CONTRACTS_FULL` when compiling for the CLI so the compiler emits the
attribute.

```csharp
using System.Diagnostics.Contracts;

sealed class Counter
{
    int count;

    [Pure] public int Read() => count;
    [Pure] public int ReadAndAdvance() => ++count;
}
```

`Read` passes. `ReadAndAdvance` fails at the increment. A write counts even if the method
later restores the value. A method may initialize a new object or array. A constructor may
initialize its receiver, and a static constructor may initialize its own type's static fields.
Add `[NoAlloc]` separately if allocations are also forbidden.

```fsharp
open System.Diagnostics.Contracts

[<Pure>]
let singleton (n: int) =
    let a = Array.zeroCreate<int> 1
    a.[0] <- n
    a
```

The prover checks the marked method on its own, including when it returns `false` or has no
other contracts. A mark on a class covers its declared methods. Marks on properties and
events cover their accessors. The check follows inline helpers and reports writes to inputs,
fields, and supported collections, as well as recognized console output. It checks for
side effects within the [supported model](support.md). Reading mutable data is allowed,
so repeated calls may return different results.

At a call with a separate contract, the prover can infer that the implementation writes
nothing or use a purity promise that it also checks. If the callee's proof fails or is
skipped, callers depending on it cannot pass. If the call may write and the contract leaves
its effects uncertain, the purity check is skipped. A `Prove.Modifies` range grants permission
to write but does not establish that a write occurs. A verified range that is empty or
confined to a fresh array is compatible with purity.

### Automatic purity inference for F# callbacks

For an ordinary F# fold, map or predicate, leave read-only helpers
unannotated. DotNetProve checks the compiled code whether the F# compiler
inlines a helper or keeps the call. For example, this count stays within
the list length in both Debug and Release.

```fsharp
let clears limit x = x > limit
let score limit n x = if clears limit x then n + 1 else n

[<Prove; NoOverflow>]
let listScore limit (xs: int list) =
    let n = List.fold (score limit) 0 xs
    0 <= n && n <= xs.Length
```

The prover follows direct calls and checks the actual closure each time
a higher-order helper invokes it. A read of a captured field can be safe
even when the field is mutable. A write to that field changes what later
iterations can observe. A fold over an arbitrary length that depends on
such a write stays unresolved. Short concrete folds can execute the
writes in order.

The [callback examples](../tests/functions-fsharp/InferredPurity.fs)
include a record query and a writer passed to the same helper. The
inference applies at the call site. To check a method's own effect
guarantee, use `[<Pure>]` or the convention below. Check overflow and
exceptions separately. A read-only helper can still divide by zero.

If a diagnostic points to the caller after inlining, try a separate
build with `-p:Optimize=false` to see the helper's name. Keep
`NoInlining` on F# ownership signatures, where the call itself
records a transfer or loan.

### F# purity by convention

Run `dotnet prove MyLibrary.dll --fsharp-purity` to check ordinary F# functions and methods
without adding attributes. The option is off by default and applies to the assembly being
checked. The signature selects which implementations to verify. It never establishes purity
by itself.

| F# signature | Checked by convention |
| --- | --- |
| `int -> int` or `Counter -> bool` | Yes |
| Record instance query `meter.Current()` or computed property `meter.Doubled` | Yes |
| Module function `unit -> int` or `int -> unit -> int` | No |
| `int -> unit` | No |
| `int -> Task<int>`, `int -> ValueTask` or `int -> Async<int>` | No |

A record instance counts as an input, even when the record has mutable fields.
The checker includes handwritten instance queries and computed getters. It skips
compiler-generated members, other parameterless methods, compiled `unit` parameters
and `unit`, `Task`, `ValueTask` or `Async` results, including generic forms.

For an intentional side effect, use `[<Impure>]` from [Prove.fs](../annotations/Prove.fs)
on the function, method or property.

```fsharp
type Meter =
    { mutable Value: int }

    member m.Current() = m.Value

    [<Impure>]
    member m.Take() =
        let value = m.Value
        m.Value <- 0
        value
```

With `--fsharp-purity`, `Current` is checked and `Take` opts out. A pure caller that
invokes `Take` still has to account for its write. Explicit `[<Pure>]` on the method,
property or type takes precedence over `[<Impure>]`. Other contracts and proof
attributes still apply.

## Checking determinism

Use `[Deterministic]` or `[<Deterministic>]` to check that changing mutable
static fields between calls cannot change the result for the same arguments.
Use the current [C#](../annotations/Prove.cs) or [F#](../annotations/Prove.fs)
annotations. The check includes [purity](#checking-purity). A method can
satisfy `[Pure]` while still reading a value that changes between calls.

```csharp
public static class Pricing
{
    public static int Offset;

    [Deterministic]
    public static int Price(int n) => n + Offset;
}
```

```fsharp
module Pricing

let mutable offset = 0

[<Deterministic>]
let price (n: int) = n + offset
```

For `n = 0`, one call can read an offset of 1 and return 1, while another
can read 0 and return 0. The diagnostic shows both field values and both
results. If the offset is a genuine input, pass it explicitly.

```csharp
[Deterministic]
public static int Price(int n, int offset) => n + offset;
```

DotNetProve runs the compiled body twice symbolically. Both calls have
the same arguments and must satisfy the entry conditions independently.
Each mutable field has one value for the duration of a call, so
`n + Offset - Offset` can prove in unchecked arithmetic. This model assumes
no concurrent writes during a call.

The check supports static, non-generic methods and F# module functions
with integer or Boolean parameters and results, including native integers.
It covers the mutable scalar fields the prover can model. Unsupported
external calls can leave a proof skipped. If a callee's contract or a loop
invariant allows multiple results, the checker can report an inconclusive
proof. Adding a precise `Contract.Ensures` or strengthening the invariant
can settle it.

## Checking spec strength with mutations

The policy accepts everyone earning at most 10,000 and rejects everyone
earning more. Would the spec catch a bug that rejects someone earning
exactly 10,000?

In this F# example, `eligible` decides who qualifies. The spec
`rejectsHighIncome` checks only that applicants earning **more than**
10,000 are rejected.

```fsharp
[<NoCompilerInlining>]
let eligible (income: decimal) = income <= 10000m

[<Prove>]
let rejectsHighIncome (income: decimal) =
    income <= 10000m || not (eligible income)
```

### Prove the spec, then test what it catches

From the repository root, build the [F# example](../tests/mutation-fsharp/Specs.fs)
and check `rejectsHighIncome`. Expect `proved`.

```sh
dotnet build tests/mutation-fsharp -c Release -o out/rules
dotnet prove out/rules/Mutation.dll --only rejectsHighIncome
```

Now select `eligible` for mutation testing. Leave the source as written.

```sh
dotnet prove out/rules/Mutation.dll --mutate --only eligible
```

Look for `decimal <= -> <` in the output. Both functions contain `<=`.
For this mutation, **DotNetProve changes only the comparison inside
`eligible`**. During symbolic execution it tries `income < 10000m` in
place of `income <= 10000m`. The spec, source files and DLL stay unchanged.

### Why the bug survives at 10,000

1. DotNetProve compares the two versions of `eligible` at the same income.
   At 10,000 the original returns `true` and the version with `<` returns `false`.
2. DotNetProve checks `rejectsHighIncome` again with the modified `eligible`.
   At 10,000 the left side of `||` is already `true`. F# skips the right
   side, so the spec never calls `eligible` for that applicant.
3. Above 10,000 the spec does call `eligible`, but both versions reject
   those applicants. The spec still passes for every income. DotNetProve
   reports `survived`.

DotNetProve tries each of these expressions separately in `eligible`.
Expect `4 mutations: 2 survived, 2 killed` and exit code 1.

| Expression in `eligible` | Example of a wrong decision | Does `rejectsHighIncome` catch it? |
| --- | --- | --- |
| `income < 10000m` | Rejects 10,000 | No (`survived`) |
| `income <= 9999m` | Rejects 9,999.50 | No (`survived`) |
| `income <= 10001m` | Accepts 10,001 | Yes (`killed`) |
| `income >= 10000m` | Accepts 10,001 | Yes (`killed`) |

### Require the spec to catch wrongful rejections

The same file already contains `exact`, a copy of `eligible` with a
different spec. `cutoff` compares the decision with the policy for
every income, including incomes at or below 10,000.

```fsharp
[<NoCompilerInlining>]
let exact (income: decimal) = income <= 10000m

[<Prove>]
let cutoff (income: decimal) =
    exact income = (income <= 10000m)
```

```sh
dotnet prove out/rules/Mutation.dll --only cutoff
dotnet prove out/rules/Mutation.dll --mutate --only exact
```

`cutoff` proves with the original `exact`. When DotNetProve tries `<`
inside `exact`, the spec compares `false` with `true` at 10,000 and fails.
Expect `4 mutations: 4 killed` and exit code 0.

For the [C# examples](../tests/mutation/Rules.cs), build `tests/mutation`
and select `Eligible` or `Exact` in that project's `Mutation.dll`.

### Reading a mutation result

- **killed** means the change breaks the method's own contract or a
  previously proved spec.
- **survived** means Z3 found different behavior and the direct specs still
  prove. Check whether the distinguishing input belongs to your intended
  domain before adding a requirement. A spec may deliberately exclude it.
- **equivalent** means both versions give the same result for every modeled
  input. For example, changing `x < y ? y : x` to `x <= y ? y : x` only
  changes which equal operand is chosen.
- **uncovered** means behavior differs and no direct `[Prove]` caller was
  found in the compiled assembly. F# can inline a small function into its
  spec. Keep the call visible with `[<NoCompilerInlining>]`.
- **inconclusive** means the run could not settle the comparison or a
  required check. Check whether a spec already fails before mutation or
  whether its assumptions contradict each other.

### Scope

DotNetProve checks the original implementation and its direct specs
before trying any mutations. For each mutation, every call to the
selected method in a spec uses the same modified body.

Without `--only`, the command scans eligible implementations in the input
assembly. Use the method name, `Type::Method` or a full IL signature to
focus on a target. Unsupported targets are omitted from the scan. Selecting
one explicitly reports why it cannot be checked.

Start with static, non-generic leaf methods taking integers,
Booleans or decimals and returning an integer or Boolean. Decimal operations
and conversions are supported. Keep loops and other helper calls outside the
target. Use static Boolean `[Prove]` specs with scalar inputs that call it
directly in the same assembly. Indirect callers and separate test assemblies
fall outside this check.

Edits cover comparisons, conditional branches, integer addition, subtraction
and multiplication, and nearby 32-bit constants outside the range −1 to 1.
A constant divisor can also double when the new value fits.
The report names compiled operations. A compiler may implement `<=` by
negating `>`, or build a decimal from several integer constants. Review
the site and witness before changing a spec. Detecting all generated edits
still leaves other mistakes possible. See [mutation reports](cli.md#mutation-reports)
for JSON fields and exit codes.

### Workflow guard mutations

Select the transition named by one or more `StateMachine` rules in the same
type. The [queue example](business-rules.md#radio-playlists-and-a-bounded-queue)
uses `--mutate --only step`. The checker first verifies each original rule.
It then forces each supported conditional branch in the transition to
take each successor in turn, keeping the evaluation of its operands.
This covers compiled guards in loop-free transitions without contracts.
Switch dispatch, branches immediately after a type test and guards inside
other methods are outside this check. Expected failures are excluded.
When transitions are overloaded, a three-argument rule selects its
transition by the state and command types. A state-only rule needs a
unique matching transition.

Forcing the lock guard to allow another track gives
`[Lock, Cue(0)]`. Both `lockBlocksCue` and `corresponds` detect the edit.
Read every rule in `killedBy` and check `unresolved` separately.
An `undetected` change passed every selected rule. It could be equivalent
or the rules could be too weak to catch it.

## Which guarantees do callers need?

Consider a discount of ten percent, rounded down to whole units. This
contract promises a nonnegative amount for a nonnegative price.

```csharp
using System.Diagnostics.Contracts;

static class Discounts
{
    public static int Discount(int price)
    {
        Contract.Requires(price >= 0);
        Contract.Ensures(Contract.Result<int>() >= 0);
        return price / 10;
    }

    [Prove]
    static bool Nonnegative(int price)
    {
        Prove.Assume(price >= 0);
        return Discount(price) >= 0;
    }
}
```

Build with `CONTRACTS_FULL` so the compiler emits the contract calls.
The [C# project](../tests/mutation/Discounts.cs) already sets this flag.
Run each command separately from the repository root. Expect `--mutate`
to exit with code 1 and `--mutate-contracts` to exit with code 0.

```sh
dotnet build tests/mutation -c Release -o out/discounts
dotnet prove out/discounts/Mutation.dll --mutate --only Discount
dotnet prove out/discounts/Mutation.dll --mutate-contracts --only Discount
```

### Changing the implementation

`--mutate --only Discount` changes the calculation inside `Discount`.
For example, DotNetProve tries `return price / 20;` in place of
`return price / 10;`. At a price of 100 the customer gets 5 off instead
of 10. Both the `Ensures` clause and `Nonnegative` require only that the
discount be at least zero. Both accept 5, so this mutation survives.

Try `--mutate --only ExactDiscount` in the C# project. DotNetProve
changes the divisor in the return statement to 20 and leaves the divisor
in `Contract.Ensures(Contract.Result<int>() == price / 10)` at 10.
Returning 5 now breaks the guarantee.

For this analysis, comparison uses the original `Requires` domain.
DotNetProve checks the changed method against its own contract, then
executes the body symbolically inside direct specs, checking preconditions
at each call. This lets a spec detect differences that a weak contract
would hide. Run ordinary proofs separately to check that the published
contract alone is enough for callers.

### Changing a guarantee

`--mutate-contracts --only Discount` keeps `return price / 10;` intact.
DotNetProve first proves `Nonnegative` using the full contract of
`Discount`. Then it checks `Nonnegative` again without letting the caller
assume `Contract.Result<int>() >= 0`. The remaining `Requires` clause
restricts the price but says nothing about the result. The proof fails
because the weaker contract allows a negative discount. DotNetProve
reports the omitted clause as `required`.

Try `--mutate-contracts --only TwoGuarantees` in the C# project.
DotNetProve withholds one clause at a time. Both `Receipt` and `Limit`
still prove without the guarantee that the discount is nonnegative.
Both lose their proof without the guarantee that the discount is at
most the price.

| Status | Interpretation |
| --- | --- |
| `required` | At least one caller lost its proof under the weaker contract. |
| `preserved` | The direct callers still prove without this clause. Other clauses may imply it. |
| `uncovered` | No direct checked caller was found in the assembly. |
| `inconclusive` | A baseline, dependency or changed proof could not be settled. Inspect individual caller results. |

### Limits of contract mutation

This mode considers direct calls in static, non-generic Boolean specs and
methods with contracts in the same assembly. It supports integer, Boolean,
decimal, string and enum parameters, including methods that return string
arrays. See the [prover's own contracts](self-verification.md#which-postconditions-support-a-caller-proof)
for a worked example. Recursive dependencies and unresolved
alias cases can leave the result inconclusive. Each omission starts from
the full contract. Two guarantees that can each be removed independently
may still be needed together. Check external consumers and the intended
API before removing any guarantee.

An annotated loop can admit states that execution never visits. When a
weakened contract fails only under a loop invariant, the analyzer retries
the failed checks from the entry state for up to two iterations per loop.
This retry applies to callers without nested loops. It can establish
`required` by finding a failure. A successful prefix leaves the original
uncertainty in place.

For example, [`Walk`](../tests/mutation/Discounts.cs) uses a fixed first
step and calls `StepSize()` on the second. Omitting the guarantee that the
step equals one allows the cursor to jump past its limit. In `EvenSteps`,
the invariant permits an odd index but the loop starts at zero and adds
two. The failure at an odd index remains `inconclusive`. See the
[type-name parser](self-verification.md#why-check-two-iterations) for a
case involving a string slice.

## Comparing two implementations

Mark the implementation you want to check with `EquivalentTo`. Name a reference
method in the same type or F# module. Include the latest [C#](../annotations/Prove.cs)
or [F#](../annotations/Prove.fs) annotations in your project.

```csharp
static class Halves
{
    static int Half(int x) => x / 2;

    [EquivalentTo(nameof(Half))]
    static int Shift(int x) => x >> 1;
}
```

```fsharp
module Halves

let half (x: int) = x / 2

[<EquivalentTo(nameof half)>]
let shift (x: int) = x >>> 1
```

At `x = -1`, the shift returns `-1` and division returns `0`. The report shows
the input and both results. Division rounds toward zero. To preserve that
behavior for negative odd numbers, use `(x < 0 ? x + 1 : x) >> 1` in C# or
`(if x < 0 then x + 1 else x) >>> 1` in F#.

If the API only accepts nonnegative inputs, state that requirement on the
annotated method. The original shift then proves for the allowed inputs.

```csharp
[EquivalentTo(nameof(Half))]
static int NonNegative(int x)
{
    Contract.Requires(x >= 0);
    return x >> 1;
}
```

- Both methods must be static and non-generic, with identical parameter
  and return types. The checker resolves overloads by signature. Use integer
  types up to 64 bits, native integers, `char` or `bool`. F# module functions
  compile to static methods. Use the compiled name if it differs.
- DotNetProve checks [purity](#checking-purity) on both bodies and compares
  their results on the same inputs. Boolean results may both be false.
  A reachable exception fails the check even if both methods would throw.
- The annotated method's `Contract.Requires` and leading assumptions define
  the input range. The reference must accept the whole range. Its
  preconditions and assumptions cannot hide a difference. Contradictory
  entry conditions [fail the proof](#checking-for-vacuous-proofs).
- If a mismatch depends on a helper contract or loop invariant, the result
  can be inconclusive. Two calls to the same helper may admit different
  results under a weak contract. Strengthen its postcondition or the loop
  invariant before treating the difference as a counterexample.
- Equality follows the compiled arithmetic, including unchecked wraparound.
  Add [`NoOverflow`](#checking-integer-overflow) to check the annotated
  implementation for overflow as well.

See the [self-checks](self-verification.md#equivalence) for three comparisons
used in DotNetProve itself.

## Checking for exceptions

Use `[NoThrow]` on a method or constructor, or `[<NoThrow>]` on an F# function.
The annotation selects the method directly. A Boolean method may return
false. Add `[Prove]` if the result must also be true.

For signed integer division, a nonzero divisor rules out only one of two
exceptions. Dividing the smallest signed integer by −1 overflows. With
`CONTRACTS_FULL` enabled, these preconditions exclude both cases.

```csharp
[NoThrow]
static int Divide(int x, int y)
{
    Contract.Requires(y != 0);
    Contract.Requires(x != int.MinValue || y != -1);
    return x / y;
}
```

```fsharp
open System.Diagnostics.Contracts

[<NoThrow>]
let divide (x: int) (y: int) =
    Contract.Requires(y <> 0)
    Contract.Requires(x <> System.Int32.MinValue || y <> -1)
    x / y
```

Remove the second precondition and the prover reports `x = -2147483648`
and `y = -1`. [Recognized entry guards](#argument-guards) also restrict
the input domain. For example, a leading `ThrowIfZero(y)` lets the method
reject zero. Checked callers must establish the guard before calling.

The prover follows inline helpers and checks explicit throws, null accesses,
array bounds, checked arithmetic and other [modeled operations](support.md).
When it uses a helper's contract in place of its body, the helper needs its
own `[NoThrow]` promise. The prover checks that promise separately. A missing
promise identifies a gap in the contract, even if the helper is safe.

A proof covers the modeled exceptions on allowed inputs. Resource exhaustion
such as running out of memory is outside the model.
Use [NoOverflow](#checking-integer-overflow) to check unchecked wraparound too.

### Catching exceptions

On .NET, the checks follow ordinary C# `try/catch` and F# `try/with` handlers.
The prover sends a modeled exception to the nearest matching handler, including
a handler for a base type. It checks the handler's return value and any new
exceptions it raises. A bare rethrow keeps the original type.

These methods handle division by zero. Signed division can still overflow.

```csharp
[Throws(typeof(OverflowException))]
static int Partial(int x, int y)
{
    try { return x / y; }
    catch (DivideByZeroException) { return 0; }
}
```

```fsharp
open System

[<Throws(typeof<OverflowException>)>]
let partial (x: int) (y: int) =
    try x / y
    with :? DivideByZeroException -> 0
```

Change the annotation to `NoThrow` and the prover reports `x = -2147483648`
and `y = -1`. Catching `ArithmeticException` handles both cases. With
`--suggest`, only exceptions that escape count toward the proposed list.
A handler that returns normally also rules out `MustThrow` for that input.

Handlers can catch exceptions from inline helpers. The prover preserves
writes made before an exception. Calls represented by contracts inside a
protected block, custom filters, `finally`, inspecting exception properties
and concurrent handlers remain unsupported. The compiler-generated type
test for a simple F# pattern is supported. Native Zero never runs ordinary
catch handlers, so the prover skips these checks on ZeroCore. The Zero
SDK's `dotnet` target uses .NET handling.

### Recovering with Zero Catch.Run

On a Zero target that supports recovery, a synchronous `Catch.Run` returns
null on success and the exception on failure. The prover follows both paths.
A recovered exception can still escape if the caller throws it again.

Use a Boolean spec to check the result as well as the exception. These
examples use the project's `ProveAttribute` and the Zero SDK's `Catch`.

```csharp
[Prove]
static bool Divide(int divisor)
{
    var error = Catch.Run(() => 100 / divisor, out int result);
    return divisor == 0 ? error is DivideByZeroException && result == 0
                        : error == null && result == 100 / divisor;
}
```

```fsharp no-check reason="Uses the Zero SDK, checked in vscode/test/zero.js"
[<Prove>]
let divide (divisor: int) =
    let mutable result = 0
    let error = Catch.Run(Func<int>(fun () -> 100 / divisor), &result)
    if divisor = 0 then (error :? DivideByZeroException) && result = 0
    else isNull error && result = 100 / divisor
```

Changing the fallback check to `result != 0` in C# gives `divisor = 0`.
The function overload writes the default result on failure. The `ref`
overload keeps writes the callback made before throwing. The action
overload returns only the error. Nested calls recover at the innermost
active call.

Check each target with its own core library and SDK references. On
WebAssembly, SDK 0.25.0 and earlier can run the callback but cannot
recover a throw. The prover reports the throwing input even if the caller
ignores the error. For newer builds, the prover checks for the
`CatchFrames.SupportsWasmExceptions` capability in the selected core
library. Recovery requires a host with WebAssembly exception handling
(`try_table`). Raw WebAssembly traps still escape the module.
It leaves potential processor faults unresolved when the selected runtime
could be UEFI. A managed proof alone leaves the native behavior open.

The model requires a known synchronous callback whose body can be checked
inline. It supports scalar results and state, null checks and type tests.
Deferred cleanup, exception properties, concurrency and allocation or
purity guarantees for `Catch.Run` remain outside the model.
`Environment.FailFast` still fails the check.

### Awaiting Zero Catch.RunAsync

Use a static Boolean task spec to check the error returned by
`Catch.RunAsync`. On targets with recovery, the error can come from the
callback itself or from a later step of the task it returns. Both
examples check that only the input 19 produces an argument exception.

```csharp
static async Task Later(int n)
{
    await Task.Yield();
    if (n == 19) throw new ArgumentException();
}

[Prove]
static async Task<bool> Late(int n)
{
    var error = await Catch.RunAsync(() => Later(n));
    return (error is ArgumentException) == (n == 19);
}
```

```fsharp no-check reason="Uses the Zero SDK, checked in vscode/test/zero.js"
let later (n: int) = task {
    do! Task.Yield()
    if n = 19 then raise (ArgumentException())
}

[<Prove>]
let late (n: int) = task {
    let! (error: exn) = Catch.RunAsync(fun () -> later n :> Task)
    return (error :? ArgumentException) = (n = 19)
}
```

Returning only `error == null` or `isNull error` gives the counterexample
`n = 19`. On WebAssembly the first suspension already fails for every
input. A callback returning `Task.CompletedTask` can still succeed.

Use the Zero SDK project check so the prover sees the target runtime and
library sources. Await the result directly. A synchronous wrapper can also
read `.Result` or `.GetAwaiter().GetResult()` immediately. Check that
wrapper with `NoThrow`, `Throws` or `MustThrow` if it might rethrow the
returned error. A task fault and an exception escaping a synchronous
method are different claims.

The prover follows one chain of known tasks, including `Task.Yield()`
and simple Zero F# `task` expressions. It checks the completed Boolean
result. Put entry assumptions in the task spec itself. If they exclude
every input, the prover reports `PROVE004`. The spec’s coverage checks
exclude assumptions and assertions inside recovery callbacks.

Scheduling, cleanup, freedom from deadlocks, discarded tasks,
arbitrary awaiters and overlapping tasks remain outside the proof.

### Checking cancellation

Use a Boolean input to check both states of a fixed `CancellationToken`.
On .NET and Zero the prover follows `new CancellationToken(cancel)`,
`CancellationToken.None`, the default token, `IsCancellationRequested`,
`CanBeCanceled` and `ThrowIfCancellationRequested()`. A requested token
throws `OperationCanceledException` at the check. A live
`CancellationTokenSource`, registrations, timers and changes from other
tasks remain outside the model.

In Zero, distinguish a callback that throws from one that returns an
already canceled task. These examples use `System`, `System.Threading`
and `System.Threading.Tasks`.

```csharp
[Prove]
static bool Requested(bool cancel)
{
    var token = new CancellationToken(cancel);
    var error = Catch.RunAsync(() =>
    {
        token.ThrowIfCancellationRequested();
        return Task.CompletedTask;
    }).Result;
    return (error is OperationCanceledException) == cancel
        && !(error is TaskCanceledException);
}
```

```fsharp no-check reason="Uses the Zero SDK, checked in vscode/test/zero.js"
[<Prove>]
let already () =
    Catch.RunAsync(fun () -> Task.FromCanceled(CancellationToken(true))).Result
        :? TaskCanceledException
```

The C# spec proves on Zero targets with recovery. WebAssembly builds
without recovery report `cancel = true` because the callback throws. The F# callback returns a
completed task, so `Catch.RunAsync` can read its failure even on
WebAssembly. Awaiting that same task **inside** the callback throws
`TaskCanceledException` and requires runtime support for recovery.

Zero's `Task.FromCanceled` and `Task.FromCanceled<T>` create a canceled
task even with `CancellationToken.None`. This rule is specific to the
Zero SDK. The returned `TaskCanceledException` passes an
`OperationCanceledException` type test. A wrapper that rethrows it needs
`[Throws(typeof(TaskCanceledException))]` because exception contracts
match exact types. A Boolean task spec that itself returns a canceled
task fails because it never supplies a Boolean result.

## Allowing specific exceptions

Use `Throws` on a method or constructor that may return normally or throw
one of the listed exception types. Repeat the attribute for each allowed
type. Matching is exact, so allowing `ArgumentException` alone still
rejects `ArgumentNullException`. A method that always returns normally
also satisfies the check. A Boolean result may be false.

Signed division has two exceptional cases. Both declarations are needed
when every pair of integers is allowed.

```csharp
[Throws(typeof(DivideByZeroException)), Throws(typeof(OverflowException))]
static int DivideEither(int x, int y) => x / y;
```

```fsharp
open System

[<Throws(typeof<DivideByZeroException>); Throws(typeof<OverflowException>)>]
let divideEither (x: int) (y: int) = x / y
```

Remove `OverflowException` and DotNetProve reports `x = -2147483648` and
`y = -1`. Remove `DivideByZeroException` and it reports `y = 0`.
The prover executes recognized argument guards even when they precede
`Contract.Ensures`. Only the path that completes an operation can reach
the next instruction. For example, a checked sum that overflows cannot
return a value to the caller.

Postconditions must hold on normal returns. An exception while evaluating
a postcondition fails the check, even if the method may throw that type.
On a permitted exceptional exit, the receiver and arguments must still
satisfy their applicable object invariants. A failed constructor need
not establish the invariant of its unfinished receiver. A handler can
restore an invariant before control leaves the method.

When a helper's contract replaces its body, mark the helper `NoThrow` or
give it a `Throws` list that fits inside the caller's list. The prover checks
the helper separately. A wider helper contract leaves the call unproved,
even if this particular input would be safe.

Use [NoThrow](#checking-for-exceptions) for a guarantee that no modeled
exception escapes. Use [MustThrow](#requiring-an-exception) to require a
particular exception. Keep the three claims on separate methods. The two
typed checks share the same [model and limits](#requiring-an-exception).

## Requiring an exception

Use `MustThrow` to check how a method or constructor rejects invalid inputs.
Put the attribute on a small spec that calls the real validator. Restrict
the spec to the inputs it should reject with a leading `Prove.Assume` or
`Contract.Requires`. The validator's argument guards run as part of this proof.

```csharp
static int Validate(int n)
{
    ArgumentOutOfRangeException.ThrowIfNegative(n);
    return n;
}

[MustThrow(typeof(ArgumentOutOfRangeException))]
static int RejectNegative(int n)
{
    Prove.Assume(n < 0);
    return Validate(n);
}
```

```fsharp
open System

let private validate (n: int) =
    if n < 0 then raise (ArgumentOutOfRangeException("n"))
    n

[<MustThrow(typeof<ArgumentOutOfRangeException>)>]
let rejectNegative (n: int) =
    Prove.Assume(n < 0)
    validate n
```

Widen either assumption to `n <= 0` and the prover reports a normal return
at `n = 0`. The exception type must match exactly. Asking for
`ArgumentException` fails when the method throws its subclass
`ArgumentOutOfRangeException`. An earlier division by zero also fails that
claim. `FailFast` and a failed assertion never satisfy it. Contradictory
preconditions leave the claim unproved.

The check follows inline helpers, recognized argument guards, immediate
throws of common framework exceptions with parameterless or string
constructors, and modeled faults such as integer division by zero, checked
arithmetic overflow, null array access, array bounds, string indexing and
out-of-range arguments to `Substring` and character `IndexOf`. A helper summarized
by its contract needs `NoThrow` so it can safely precede the rejection.
A failed precondition at a call site gives no evidence of a runtime throw.
Custom exception constructors, [unsupported handlers](#catching-exceptions) and unmodeled operations
can leave the proof unresolved. Use separate specs for the valid and invalid
input domains. See the [C#](../tests/csharp/MustThrow.cs) and
[F#](../tests/fsharp/MustThrow.fs) regression examples.

## Checking integer overflow

Use `[NoOverflow]` on a method or constructor, or `[<NoOverflow>]` on an F# function.
Copy the [C#](../annotations/Prove.cs) or [F#](../annotations/Prove.fs) annotations into
your project. The mark selects a method on its own. It leaves the runtime code unchecked.

```csharp
[NoOverflow]
static int Total(int price, int quantity)
{
    Contract.Requires(price >= 0 && price <= 1_000_000);
    Contract.Requires(quantity >= 0 && quantity <= 2_000);
    return price * quantity;
}
```

```fsharp
open System.Diagnostics.Contracts

[<NoOverflow>]
let total (price: int) (quantity: int) =
    Contract.Requires(price >= 0 && price <= 1_000_000)
    Contract.Requires(quantity >= 0 && quantity <= 2_000)
    price * quantity
```

The largest permitted total is 2,000,000,000. Without the upper bounds,
46,341 × 46,341 is one possible failure. The mathematical result is
2,147,488,281 and an unchecked `int` wraps to −2,147,479,015.
Widen an operand before multiplying if those inputs should be accepted.
Casting the product to `long` afterward leaves the overflow in place.

The prover checks each executed integer addition, subtraction, multiplication,
negation and narrowing integer conversion in the IL it models. This includes
intermediate results and inline helpers. Catching an overflow or allowing
`OverflowException` in a `Throws` list still fails `NoOverflow` when a
checked operation, conversion or signed division overflows. An explicit
`throw new OverflowException()` alone does not count as numeric overflow.

For `nint` and `nuint`, use `--widths 32,64` to check both targets.
A helper used through its contract
must also promise `[NoOverflow]`. The prover verifies that promise separately.
A leading `Prove.Assume` can restrict the inputs. A later assumption cannot
erase an earlier failure.

Unchecked IL does not distinguish signed and unsigned addition, subtraction
or multiplication. The checker uses typed operands and direct stores or returns.
When the types conflict or none are known, it checks both interpretations.
This can produce conservative warnings. A same-width cast can disappear
during compilation, so a proof covers the inferred IL interpretation.
Use explicit checked arithmetic where the source interpretation matters.
The mark does not check bits discarded by shifts, pointer arithmetic,
floating-point rounding or operations optimized away by the compiler.

## Checking allocations

Both the CLI and the [VS Code extension](https://marketplace.visualstudio.com/items?itemName=novian.dotnetprove)
support allocation checks. The attribute is included in [Prove.cs](../annotations/Prove.cs)
and [Prove.fs](../annotations/Prove.fs).

Mark a method or constructor with `[NoAlloc]` in C# or `[<NoAlloc>]` in F#. The prover checks it
even without a contract or a `[Prove]` attribute. A Boolean method may return false. Add
`[Prove]` to require a true result as well.

```csharp
[NoAlloc]
static int ScratchSize(int n)
{
    Contract.Requires(n >= 0 && n <= 8);
    return n <= 8 ? 8 : new byte[n].Length;
}
```

The precondition rules out the allocation. The same applies to an initial `Prove.Assume` or
`Contract.Assume`. A later assumption cannot excuse an earlier allocation in the body.
Remove the upper bound and the prover reports an
input that reaches `new byte[n]`. An allocation in an inline helper is reported at the helper's
source line. A call proved through a contract needs a `[NoAlloc]` promise on the callee too,
and the prover checks that promise even with `--only`.

The check covers array and class creation, boxing a value, and known native allocators such as
`NativeMemory.Alloc`, `Marshal.AllocHGlobal` and native imports of `malloc`. Constructing a struct checks its
constructor. The prover conservatively counts operations that may allocate, including string
concatenation and collection growth. It also counts modeled exception creation on the paths
that throw, even when a handler catches the exception or `Throws` permits it. For example,
a canceled token's `ThrowIfCancellationRequested()` can allocate an `OperationCanceledException`.
Rethrowing the same object incurs no second allocation.
The check covers modeled IL, excluding runtime overhead,
JIT optimizations and one-time type initialization. Unsupported code can still cause a skip.

## Checking ownership transfers

**Experimental.** Use [DotNetProve 0.1.8 or newer](cli.md#install-as-a-net-tool)
with matching [C#](../annotations/Prove.cs) or [F#](../annotations/Prove.fs)
annotations.

A parser hands a buffer to another component. Can the parser still use
a view it took earlier? Run these two callers from the repository root.

```sh
dotnet build tests/no-escape -c Release
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only ReuseView
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only LastUse
```

### Move the last read before the handoff

```csharp
static int Consume([Owned] byte[] data) => data.Length;

[return: BorrowedFrom(nameof(data))]
static byte[] View([Borrowed] byte[] data) => data;

static int ReuseView([Owned] byte[] data)
{
    var view = View(data);
    Consume(data);
    return view.Length; // Fails here. The view depends on data.
}

static int LastUse([Owned] byte[] data)
{
    int n = View(data).Length;
    return n + Consume(data); // Proves. Only the integer survives.
}
```

| Mark | What the checker requires |
| --- | --- |
| `[Owned]` on a parameter or field | Move an owner into the call or field. All old aliases become unusable. |
| [`[OwnedElements]`](how-to/own-queue-items.md) | Require independent mutable entries on an owned or mutably borrowed queue or stack. |
| `[return: Owned]` | Hand the caller a fresh array or a live owner on every normal return. |
| `[Borrowed]` | Read the reference without writing through it, moving it or storing it. |
| `[BorrowedMut]` | Lend exclusive write access for this call. The callee can lend it again, but cannot move or store it. |
| `[return: BorrowedFrom(nameof(data))]` | Return a shared view of the named input or one of its children. A move, write or mutable loan invalidates earlier views. |
| `[return: BorrowedMutFrom(nameof(box))]` | Return a writable view of a mutable input or its owned field. Finish using it before accessing the parent again. |
| `[CheckOwnership]` | Check a caller whose signature has no ownership markers. A marked signature already starts a check. |

**Two possible sources.** A chooser can declare
`[return: BorrowedFrom(nameof(a), nameof(b))]` when both inputs are
`[Borrowed]`. If either could supply the result, moving either one before
the last read fails. See [Choose and EitherLifetime](../tests/no-escape/Transfers.cs).

### Lend a buffer for editing

```csharp
public static void Edit([BorrowedMut] byte[] data) => data[0] = 1;

[return: Owned]
public static byte[] HandBack([Owned] byte[] data) => data;

[CheckOwnership]
static int Chain()
{
    var data = HandBack(Create());
    Edit(data);
    return Consume(data);
}
```

`Create` [returns a fresh four-byte array](../tests/no-escape/Transfers.cs).
`HandBack` moves it twice, into the method and back to the caller.
`Edit` lends it for one call. The caller can still pass it to `Consume`.

| Try this change | Result |
| --- | --- |
| Save `View(data)` before `Edit` and read that view afterward | Fails because the view is stale |
| Read the view's length before `Edit` and keep only the integer | Proves |
| Pass the same array as both a mutable and a shared input | Fails because the arguments overlap |
| Return a mutable loan as `[return: Owned]` | Fails because the callee never owned it |

### Borrow a child from its parent

```csharp
[return: BorrowedFrom(nameof(packet))]
static byte[] Payload([Borrowed] Packet packet) => packet.Data;
```

The [packet example](../tests/no-escape/Transfers.cs) reads a reference
field. `Payload(packet)` stays tied to `packet` through direct helpers
and simple getters. Read the payload before sending the packet to a new
owner. A saved payload cannot be read after the handoff, written through
or transferred separately. Two fields can point to the same object.

### Move a buffer into a field

A packet editor needs temporary write access to a buffer. The box
owns that buffer. Mark the field with `[Owned]` and give the editor a
mutable loan tied to the box.

```csharp
public sealed class Box
{
    [Owned] public byte[] Data;
}

static void Replace([BorrowedMut] Box box, [Owned] byte[] data)
    => box.Data = data;

[return: BorrowedMutFrom(nameof(box))]
public static byte[] EditData([BorrowedMut] Box box) => box.Data;
```

**The handoff.** After `Replace(box, data)`, use `box.Data` to reach
the new buffer. Reading `data` or a saved alias fails. A shared box cannot
accept a new owner. A borrowed buffer cannot be moved into the field.

**The last use.** This [C# test](../tests/no-escape/Graphs.cs) reads an
old view after replacing the buffer.

```csharp
static int AfterDirectReplacement([Owned] Box box)
{
    var old = EditData(box);
    box.Data = new byte[8];
    return old.Length; // Fails here. The mutable loan ended.
}
```

Save the length before replacing the field to keep the integer. To edit
the replacement, call `EditData(box)` again after the assignment.

| Try the [graph checks](../tests/no-escape/Graphs.cs) with `--only` | Expected result |
| --- | --- |
| `LastLoanUse` | Proves. The last write through the view happens before the handoff. |
| `SharedSiblings` | Fails. Both fields hold the same array. Using the second field ends the first loan. |
| `SequentialSiblings` | Proves. The first field's last use precedes the second access. |
| `SeparateRoots` | Proves under the entry assumption that the two boxes have exclusive access to separate graphs. |

**How far does the loan reach?** A mutable view ends when the owner
uses the whole object again or lends the same child again. Two fields
share a lifetime until the checker can establish that they are independent.

### Move one field out

A sender needs the left buffer now. The editor still needs the right
one. The [C# example](../tests/no-escape/PartialMoves.cs) gives each
`[Owned]` field a separate array in the constructor.

```csharp
using System.Threading;

[CheckOwnership]
static int Split()
{
    var pair = new Buffers(new byte[4], new byte[8]);
    var right = pair.Right;
    var left = Interlocked.Exchange(ref pair.Left, null);
    right[0] = 1;
    return TakeBuffer(left) + right.Length;
}
```

`Interlocked.Exchange` returns the old array and clears the field.
A plain read of `pair.Left` would borrow it. After the exchange, the
object is **partially moved**. Its aliases see the same empty field.

| Next operation | Outcome |
| --- | --- |
| Write through `right` | Allowed. The constructor used two separate owners. |
| Read `pair.Left` or take it again | Fails. The field is empty. |
| Pass `pair` or an alias to `SendPair` | Fails until every path refills the field. |
| Assign `pair.Left = new byte[2]`, then pass the pair | Allowed. A saved view of the old left buffer stays invalid. |

**Try the failure and the fix** from the repository root.

```sh
dotnet build tests/no-escape -c Release
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only MaybeRefilled
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only BothRefilled
```

**When can a field leave?** The caller must own the parent. A checked
local constructor can establish separation by copying distinct owners
into different fields. A later handoff can establish it for the field
being replaced. For an incoming sealed class with only scalar fields
and one primitive array, the array has no sibling that can alias it.

When a constructor shares one argument across two fields, or an incoming
pair might already share a buffer, extraction stays unresolved. Distinct
field names alone give no guarantee. This check covers ownership on normal
paths. It makes no claim about concurrent access.

### Borrow array elements and slices

A packet has two header words followed by two payload words.
Can you keep both spans live while editing them?

```csharp
using System;

public static int Adjacent([Owned] int[] data)
{
    var left = data.AsSpan(0, 2);
    var right = data.AsSpan(2, 2);
    left[0] = 1;
    right[0] = 2;
    return left[0] + right[0];
}
```

**Yes.** The second argument is a count. The left span covers indices
0 and 1. The right span starts at 2, where the left span ends.

| Change | What happens |
| --- | --- |
| Start the right span at 1 | Both spans cover index 1. The next use of `left` fails, even if it reads only `left[0]`. |
| Finish using `left` before taking the second span | Overlap is allowed because the first loan has ended. |
| Take `ref int item = ref data[1]` | It borrows one element. It overlaps the left span only. |
| Take two overlapping `ReadOnlySpan<int>` views | Both readers can keep using their views. |
| Hand `data` to an `[Owned]` parameter | Every saved view of the array expires. |

**Try both outcomes** with the [C# fixture](../tests/no-escape/ArrayLoans.cs).
The [F# fixture](../tests/no-escape-fsharp/Rows.fs) uses `Span<int>(data, 0, 2)`.

```sh
dotnet build tests/no-escape -c Release
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only Adjacent
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only OverlappingSlices
```

**What about an array of objects?** Storing an owned item in a tracked
array moves it. Reading `items[0]` grants shared access. Two slots may hold
the same object, so replacing a slot invalidates saved element views
across the array. A helper can tie a shared result to `items` with
`[return: BorrowedFrom(nameof(items))]`.

**Scope of this check** · Use a direct primitive array and literal
offsets and counts to show separation. An unknown range may overlap any
nonempty range on the array. Check
bounds and nulls separately, including empty slots in a reference array.

### Return a span tied to an array

A packet parser returns a view of the first two words. Can the caller
still use that view after it sends the packet to another owner?

| The caller needs | Mark the array | Mark the result |
| --- | --- | --- |
| A writable `Span<int>` | `[BorrowedMut]` | `[return: BorrowedMutFrom(nameof(data))]` |
| A `ReadOnlySpan<int>` | `[Borrowed]` | `[return: BorrowedFrom(nameof(data))]` |

The same markers cover whole arrays. For example, a method returning
`ReadOnlySpan<int>` can use `return data;`. A writable result can use
`return data.AsSpan();`. A write anywhere in the array conflicts with a
saved view of the whole array.

**C#** · The view expires when `SendPacket` takes ownership.

```csharp
[return: BorrowedMutFrom(nameof(data))]
public static Span<int> Header([BorrowedMut] int[] data) => data.AsSpan(0, 2);

static void SendPacket([Owned] int[] data) { }

static int PacketAfterSend([Owned] int[] data)
{
    var header = Header(data);
    SendPacket(data);
    return header[0]; // Fails here. The array has moved.
}
```

**Fix** · Save `int word = header[0]` before the handoff and return
`word` afterwards. That integer is independent of the array.

**F#** · A stable `let` binding can still refer to a stale view.
This read fails after an overlapping write through the original array.

```fsharp
open System
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("data")>]
let readHeader ([<Borrowed>] data: int[]) = ReadOnlySpan<int>(data, 0, 2)

[<MethodImpl(MethodImplOptions.NoInlining)>]
let staleHeader ([<Owned>] data: int[]) =
    let header = readHeader data
    data[0] <- 7
    header[0]
```

**Run the C# failure and fix** from the repository root.

```sh
dotnet build tests/no-escape -c Release
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only PacketAfterSend
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only PacketLastRead
```

**Which views can coexist?**

- [EditPacket](../tests/no-escape/SpanReturns.cs) keeps two writable
  views live. Each helper only slices its array at fixed, disjoint indices.
- A helper with additional operations can touch the whole input.
  Returning a disjoint range alone cannot protect an earlier view.
- If branches return different slices, the caller must be safe for
  every possible slice. Name every possible input in the return marker.
- To narrow an existing view, [pass a span to a helper](how-to/borrow-spans.md).
  A borrowed span cannot extend a ZeroCSharp arena lifetime.

### Keep F# calls visible

An F# `let` keeps the binding stable. An alias can still change the array.
Use `NoInlining` on every function with an ownership parameter or return in
the assembly. Otherwise the compiler can erase a handoff and the checker
skips ownership verification. See [the F# callers](../tests/no-escape-fsharp/Rows.fs).
The same rule covers each F# library that the assembly references. A
Release build can inline a library helper into its caller. The checker
reads those libraries to confirm the attribute. With `--no-neighbours`,
pass each one with `--ref`.

```fsharp
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("data")>]
let view ([<Borrowed>] data: byte[]) = data

[<MethodImpl(MethodImplOptions.NoInlining)>]
let consume ([<Owned>] data: byte[]) = data.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
let lastUse ([<Owned>] data: byte[]) =
    let size = (view data).Length
    size + consume data

[<MethodImpl(MethodImplOptions.NoInlining)>]
let edit ([<BorrowedMut>] data: byte[]) = data[0] <- 1uy

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: Owned>]
let handBack ([<Owned>] data: byte[]) = data
```

Use a field for the [F# box example](../tests/no-escape-fsharp/Rows.fs).
The `let` binding of a view can stay the same while its loan expires.

```fsharp
open System.Runtime.CompilerServices

[<Sealed>]
type OwnedBox() =
    [<DefaultValue; Owned>]
    val mutable Data: byte[]

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedMutFrom("box")>]
let editData ([<BorrowedMut>] box: OwnedBox) = box.Data

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: Owned>]
let unpack ([<Owned>] box: OwnedBox) =
    System.Threading.Interlocked.Exchange<byte[]>(&box.Data, null)
```

### What a passing check covers

- **Entry assumptions.** Each `[Owned]` or `[BorrowedMut]` input has
  exclusive access on entry, including mutable children reached through
  fields. Check callers too. Unmarked reference inputs grant no ownership.
  External callers receive no runtime enforcement.
- **Unmarked results.** A helper without `[return: Owned]` returns no
  owner. A caller can read such a result. Passing it as the source of a
  `[BorrowedFrom]` or `[BorrowedMutFrom]` result skips the check, since a
  later write could not end that view. The same applies to an array that
  an unmarked helper allocates for itself and to a source that might be
  null. Adding such a mutable item to an F# list or map skips the check
  too. Mark the factory `[return: Owned]` or mark the helper's signature.
- **Fields.** Mark the method or its signature to start a check. A field
  marker alone does not select its callers. Moves require a directly
  resolved local instance field. Simple local constructors can copy
  arguments into owned fields. Extraction requires the direct
  `Interlocked.Exchange(ref field, null)` pattern. Custom initialization,
  indirect field addresses and ambiguous receivers can leave a check open.
- **ZeroCSharp.** Combine `[CheckOwnership]` with [`[NoEscape]`](#checking-arena-lifetimes).
  A borrow from an arena row expires at disposal. Moving a reference
  cannot extend the row's lifetime. You can move a mutable buffer into
  a list, queue or stack created in the same row. Reading or removing
  the buffer preserves its row lifetime. If the collection might outlive
  the row, the checker rejects the store. Storing a row value in an
  owned field is still rejected, even within the same row.
- **Lists.** [Borrow a list across edits](how-to/borrow-lists.md).
  Take a new span or enumerator after a structural change to a
  `List<T>` or F# `ResizeArray<T>`.
- **Dictionaries.** [Borrow a dictionary value](how-to/borrow-dictionary-values.md).
  Mutable values move on insertion. A direct test of `TryAdd` preserves
  the owner on failure. Reference lookups give shared access.
- **HashSet.** [Keep a cursor after a duplicate](how-to/borrow-sets.md).
  Successful insertion moves a mutable object. A direct test of a failed
  insertion or removal preserves existing borrows.
- **Queues and stacks.** [Recover an item owner](how-to/own-queue-items.md)
  after removal. Peeking always borrows a mutable item.
- **F# collections.** [Trace shared references](how-to/borrow-fsharp-collections.md)
  across persistent list, map and set updates.
- **Loops.** [Keep new borrows within their iteration](how-to/iteration-borrows.md).
  A reference to a span enumerator's current element expires on the next
  `MoveNext()`. Copy the element value to keep it.
- **Limits.** The checker follows compiled direct calls and joins possible
  paths conservatively. Each frame supports 54 slots across arguments,
  allocation sites, owned results, field views and array ranges. General exception handlers
  remain outside this model. A skipped check leaves the claim open.
  Check nullability, bounds and exceptions separately.

## Checking arena lifetimes

For a synchronous loop in a Zero SDK project, start with a temporary scope.
Use an explicit arena when the caller owns the storage or needs to choose
what to copy out. A one-shot program can keep its ordinary entry point.

The native SDK checks supported temporary scopes at build time without
attributes. For a separate DotNetProve check, mark the method that opens
the scope with `[NoEscape]` in C# or `[<NoEscape>]` in F#. Combine it with
`CheckOwnership` to check transfers too. Use a prover build with temporary
scope support. A pass in one checker does not establish a pass in the other.

### Temporary scopes in ZeroCSharp

With a Zero SDK that provides `Temporary.Open()`, you can use the same check
on [C# `using`](../tests/zero/Temporary.cs) and F# `use` bindings. Supply the
matching zerocore with `--corelib` and the implementation of `BflatLib.dll`
with `--ref`. The compiler-generated cleanup must dispose the token it opened.
A reference used after disposal fails even if the next scope reuses the storage.

For [F# `temporary { }`](../tests/zero-temporary/Rounds.fs), also supply the
Zero implementations of `FSharp.Control.dll` and `FSharp.Core.dll`. The checker
checks each inlined `Return` or `Zero` against the matching `Finish` on the active
scope. Conditional returns can share a `Finish` through forward jumps. When the
compiler keeps `Delay` and `Run`, the checker follows the generated callback under
the temporary allocator. It applies the enclosing function's `CheckOwnership`
to fresh allocations in that callback. It supports a fresh closure capturing
only the builder, supported scalar values and strings. Other callback shapes
can be skipped.

A `NoEscape` check can follow reads and writes of primitive array elements
inside a temporary scope. Check array bounds separately.

The model trusts the builder to copy a returned string out and accepts unit
and supported primitive results. A string created by `String(s.AsSpan())`
inside the scope still belongs to that scope. Storing it in a static before
returning it fails. The model also assumes Zero's `Array.zeroCreate` allocates
in the current scope. These checks cover normal execution and assume the
runtime implements allocation, copying and cleanup correctly.

Run with `--widths 32,64` and inspect each named verdict. Try a valid
read before disposal and repeat it after disposal. For F#, check both
optimization modes. A proof of the callback checks reference lifetimes
only. The native SDK rejects a retained builder callback with `ZERO036`
because it can allocate a closure before the scope opens. With optimization
off, use `use scope = Temporary.Open()` and finish reading the result
before disposal. The SDK can also refuse conditional returns that
DotNetProve can follow. The C# `Temporary.Run`
callback overloads are outside this proof model.

### Directly awaited Zero request helpers

For a native `Temporary.AsyncHandler`, mark the static handler or one of its
helpers with `[NoEscape]` or `[<NoEscape>]`. Use the checked SDK's implementation
assemblies as above, including a `BflatLib.dll` with request tracking. The
method must return `Task<int>` and take either no arguments or one integer.
The caller must keep the returned task in the same request and wait for it.

The checker inspects every instruction in the [C# state machine](../tests/zero-temporary/Requests.cs)
or [F# task continuations](../tests/zero-temporary/Requests.fs). It follows
same-assembly helpers and checks each use for a direct `await` or `let!`.
A static store, dropping a task or saving it for a later wait fails.
Unknown calls, recursion, other parameter types and combining this check
with ownership annotations remain unsupported.

This is a normal-path lifetime check under the SDK's request discipline.
It assumes compiler-generated task machinery, the SDK's checks on the
caller, and a runtime that keeps the allocator alive and drains started
tasks before cleanup. It does not verify external callers, type initializers,
exception propagation, termination or the implementation of the scheduler.
Run the native tests for faults, cancellation and failed wait registration.

### Explicit arena example

In ZeroCSharp, disposing `arena.OpenObjectScope()` reclaims the objects created
inside the block. An ordinary string reference can still point at that storage.
The examples below use the experimental `NoEscape` attribute. For projects
without the Zero attributes, see [Prove.cs](../annotations/Prove.cs) or
[Prove.fs](../annotations/Prove.fs) and the [F# use binding](../tests/no-escape-fsharp/Rows.fs).
The method can allocate within the supported model. A separate `[NoAlloc]` check forbids allocations.

```csharp
[NoEscape]
static int Count(Arena arena, DbDataReader reader)
{
    int total = 0;
    while (reader.Read())
    {
        unsafe
        {
            using (arena.OpenObjectScope())
            {
                string name = reader.GetString(0);
                Console.WriteLine(name);
                total += name.Length;
            }
        }
    }
    return total;
}
```

The caller owns the arena and reader. The integer can cross the scope boundary.
Returning `name`, saving it to a field or array, or using it in the next iteration
can leave a dangling reference. To keep a string, copy it through the active scope
while the row is live.

```csharp
[NoEscape]
static string KeepCopy(Arena arena, DbDataReader reader)
{
    unsafe
    {
        using var scope = arena.OpenObjectScope();
        return scope.CopyOut(reader.GetString(0));
    }
}
```

The copy belongs to the previous allocator and follows **its** lifetime. That
allocator must outlive the row and allocate outside the storage being rewound.

### Following helper calls

Mark the entry point once. The checker follows helper bodies automatically,
including helpers in other assemblies. A helper can give its caller the row
string while the row is still live.

```csharp
static string Name(DbDataReader reader) => reader.GetString(0);
static int Measure(string text) => text.Length;

[NoEscape]
static int MeasureRow(Arena arena, DbDataReader reader)
{
    unsafe
    {
        using (arena.OpenObjectScope())
            return Measure(Name(reader));
    }
}
```

Here `Name` allocates in the caller's active scope. `Measure` consumes the
string and returns a number. A helper that stores the string in a static field
instead would fail at the store. The diagnostic names the helper and its
callers. With `--report msbuild` and the helper's PDB, it points to the write
in the helper's source file.

The checker tracks the receiver, each argument and the active allocator separately.
A helper called inside a row scope can publish a new row object even if it takes
no arguments. A helper called outside the scope can open its own scope. It must
copy out any string it creates there before returning it. Opening another scope
while one is active is unsupported.

For recursive calls, the checker revisits callers as more return lifetimes become
known. A result covers normal returns only. It does not establish termination.
A helper with no known normal return or more than 256 lifetime combinations
leaves the method unverified.

Use the implementation assembly for each dependency. The CLI searches neighboring
assemblies by default. Pass `--ref path/to/Library.dll` if needed. See the
[F# examples calling C# helpers](../tests/no-escape-fsharp/Rows.fs).

### What a lifetime result covers

The checker follows compiled IL through branches and loops until the set of
possible lifetimes stops changing. It tracks the evaluation stack, arguments
and locals. Each disposal expires the current row's references, even when
the next iteration opens a scope at the same instruction. It checks the
compiler's `finally` for a matching disposal. It supports consecutive scopes.

- **Proved** means no modeled row reference escapes or is read after disposal
  on any analyzed path. This check covers normal execution. It says nothing
  about exceptions escaping a scope, native memory usage or arithmetic overflow.
- **Possible arena escape** or **possible use after object scope disposal**
  fails the check. This analysis considers both sides of branches, even when a
  path is infeasible. It rejects all field and array stores of row references,
  including stores into another row object. There is no solver witness.
- **Skipped** also fails the check. Examples include missing helper bodies,
  calls with unresolved virtual dispatch, generic and by-reference helpers,
  custom constructors, manual disposal, nested scopes, other exception handlers,
  arbitrary closures and async state machines outside the Zero request subset. Combining attributes still requires each
  check to pass. The ordinary contract checker can skip a method containing
  `try/finally`.

The model assumes valid IL and the ZeroCSharp implementations of the named APIs.
It trusts `OpenObjectScope`, `Dispose`, `CopyOut(string)`, reader `Read()` outside
the scope, `GetString(int)`, string length, two-string concatenation and synchronous
`Console.WriteLine(string)`. It assumes these specific APIs, including reader
overrides, do not retain row references or publish internal allocations.
It does not inspect their implementations, type initializers or native code.
Do not apply the result to a custom reader or a redirected console that can retain the string. The checker also tracks arrays,
boxing, `new object()` and `new string(char, int)`. Keep the `unsafe` block and
review the runtime assumptions.

For [Zero collection checks](../tests/zero/Loans.cs), supply the selected
zerocore with `--corelib` and the implementation of `BflatLib.dll` with
`--ref`. The checker recognizes `CollectionsMarshal.AsSpan` in zerocore
and array `AsSpan` overloads in BflatLib that forward to a zerocore span
constructor. It assumes Zero lists, queues and stacks with a
saved `CollectionHome` allocate replacement storage in their original home.
This lets an outer list grow inside a scope. Its elements still have to
survive the scope. The checker does not verify the allocator itself.

Try the [C# fixtures](../tests/no-escape/Rows.cs) with a build of this branch.
The fixture declares the arena signatures so it needs no database or ZeroCSharp
installation. `Count` should prove. `ReturnRow` should fail because it
returns a string allocated inside the arena scope.

```sh
dotnet build tests/no-escape -c Release
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only Count
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only ReturnRow
```

## Interface contracts

Use the standard Code Contracts pair of attributes. Put `[ContractClass]` on
the interface and `[ContractClassFor]` on an abstract companion. Compile both
with `CONTRACTS_FULL`. The companion supplies the contract expressions for
each member. The prover checks the concrete implementation, including an
explicit implementation or an override. No `[Prove]` marker is needed.

See the [C# stock feed walkthrough](how-to/check-substitution.md). In F#,
define the two types together so their attributes can refer to each other.

```fsharp
module Hierarchy

open System.Diagnostics.Contracts

[<ContractClass(typeof<PriceContract>)>]
type IPrice =
    abstract Quote: int -> int

and [<AbstractClass; ContractClassFor(typeof<IPrice>)>] PriceContract() =
    interface IPrice with
        member _.Quote amount =
            Contract.Requires(amount >= 0)
            Contract.Ensures(Contract.Result<int>() = amount)
            0

type ExactPrice() =
    interface IPrice with
        member _.Quote amount = amount
```

### Check each implementation

Run `dotnet prove Specs.dll --only Quote`. This also selects implementations
with qualified names such as `Hierarchy.IPrice.Quote`. Changing the body to
`if amount = 5 then 0 else amount` produces a counterexample at `5`.
Adding `Contract.Requires(amount > 0)` to the original body fails at `0`.

- Each implementation must accept every input its interface allows.
  It may accept more. Its own contract still applies over its own domain.
- Each normal return must satisfy the interface's `Ensures` on the inputs
  that interface accepts. If two interfaces share a method, each promise
  is checked on its own domain. When a subclass implements an interface
  using an inherited method, its invariant applies to that check.
  Contradictory requirements leave no valid
  input and fail the check.
- At a call through an interface with a known receiver, the caller must
  establish the interface precondition. The proof also checks the selected
  implementation. A direct call through the concrete type uses that type's
  own rules.
- Use non-generic abstract instance members with integer, Boolean or
  character parameters and a result of those types or `void`. Express the
  contract with arguments, constants, `Contract.Result` and
  `Contract.OldValue`. Companion fields, arbitrary helper calls, generic
  interfaces and default implementations are outside this check.
- Check each implementation assembly. The result covers the implementations
  found there. If a separate DLL defines the interface, keep it beside the
  implementation DLL for automatic discovery. To select a specific copy,
  use `--no-neighbours --ref path/to/Api.dll` and supply any other references
  explicitly. Loading two copies makes the contract ambiguous.
  A call on an arbitrary .NET interface input still has
  [open dispatch](support.md#objects-and-types). A missing or skipped
  implementation leaves its guarantee open.

## Object invariants

An ordinary class with state works the same way. `[ContractInvariantMethod]` with `Contract.Invariant`
(as in Code Contracts) states what holds of every object between calls:

```csharp
public sealed class Account
{
    public int Balance { get; private set; }
    public int Limit { get; }

    [ContractInvariantMethod]
    void ObjectInvariant()
    {
        Contract.Invariant(Balance >= 0);
        Contract.Invariant(Balance <= Limit);
    }

    public Account(int limit)
    {
        Contract.Requires(limit >= 0);
        Contract.Ensures(Balance == 0 && Limit == limit);
        Limit = limit;
    }

    public void Withdraw(int amount)
    {
        Contract.Requires(amount > 0 && amount <= Balance);
        Contract.Ensures(Balance == Contract.OldValue(Balance) - amount);
        Balance -= amount;
    }

    public bool TryWithdraw(int amount)   // the invariant is all it needs
    {
        Contract.Requires(amount > 0);
        if (amount > Balance)
            return false;
        Withdraw(amount);
        return true;
    }

    [Prove]                               // any account anyone passes in
    static bool NeverNegative(Account acc, int amount)
    {
        Prove.Assume(amount > 0);
        acc.TryWithdraw(amount);
        return acc.Balance >= 0 && acc.Balance <= acc.Limit;
    }
}
```

### Who must establish the invariant?

- **The constructor must establish it.** A method that isn't private and changes the object assumes
  it on entry and must leave it true on every return. A method that forgets the limit fails with
  `breaks the invariant of Account ... this = { Balance = 519, Limit = 262144 }`.
- **Calls:** a call to such a method must find the invariant true. A method of the class that broke it
  for a while and then calls `Deposit` fails with `breaks the invariant of Account before calling
  Account::Deposit`. After the call the caller may rely on the invariant again.
- **Inputs:** an argument of the class comes with its invariant, so a spec about "any account" needs
  no `Assume` about its fields. So does `this` of a method that isn't private. A private method may
  run while the invariant is broken, so its `this` doesn't.
- **Arguments.** A call that uses a contract must establish each object argument's invariant.
  A method that can write memory must preserve it on every normal return, even if the method
  returns `void` or reassigns the parameter. The prover also checks externally callable methods
  without a contract for this, while still reading their bodies at calls.
- **Fields and results.** A contract can rely on the entry invariant of an object held in a direct
  field of the receiver or a reference argument. The caller must establish it before the call.
  Reading the field again after a write through an alias does not restore the invariant.
  A contracted method must establish the declared result type's invariant on return.
  If a call may change arbitrary memory, a field first read afterward can require an explicit
  guarantee from that call. The prover also makes no such assumption for deeper field chains.

### What callers know after a call

- **Callers see only contracts.** Each method that isn't private and changes the object is proved on
  its own, and its callers no longer read its code. They learn only its `Ensures` and the invariant.
  A method without an `Ensures` tells its callers nothing about what it changed, so specs that
  passed before you added an invariant can start failing. Give such methods an `Ensures` that says
  what they change. Methods that change nothing, such as getters, are still read as before.
- **Only the class changes its fields.** The prover assumes, as Code Contracts did, that no other code
  writes the fields. Use private setters or private fields. An inline helper can still work on a
  half-updated `this` before its caller restores the invariant.

### Calls that can re-enter the object

A callback can change an object long after its creator returns. The prover checks
the receiver on return from a method used as a delegate or a lambda that captures
only `this`. It also checks C# and F# closures that capture one object with an
invariant and simple integral values. An ordinary captured reference may be null,
even though the closure itself is always present. If a callback may write through a captured holder or array, has more
complex captures, or uses an iterator or async state machine, the prover reports the
unsupported writer as skipped. Proofs that rely on the affected invariant stay
unproved, including when selected with `--only`.

### Inherited invariants

A derived class inherits every base invariant. A local invariant adds to
the inherited conditions. For example, a base account may require
`balance >= 0` and a capped account may also require `balance <= 10`.
A method on the capped account must then preserve both bounds. An argument
declared as the base type supplies only the base guarantee.

The prover runs the base initializer on the derived object and checks
construction. It also checks inherited methods that can write state
against the stronger invariant. A virtual call uses the subclass override
when one exists. A direct call to `base.Reset()` still runs the base method.
A base method setting `balance = 100`
can satisfy the base rule and still fail on the capped account. Change
the method or the hierarchy if the subclass cannot honor the base API.

Keep the hierarchy in the specs assembly for these checks. Encapsulate
writes in the hierarchy and check the complete assembly, including
constructors. A filtered run checks the selected methods and their proof
dependencies. It does not establish that every possible writer is safe.

### Records and unions

**Records.** An immutable type changes only when it is made, so its invariant is a rule about who can
make one. A private constructor (or any non-public one of a sealed class) that states no contract of
its own is checked where `new` calls it, so a factory with a `Requires` is what establishes the
invariant. A public method with no contract that makes such an object (directly, by an F# union's
`NewX`, or through a contract-less method of its assembly) is proved too, as code outside may call it.
A constructor that may be a derived class's base, or a struct's, is proved on its own. The copy behind C#'s `with` and F#'s `{ r with ... }`
is checked the same way. An object a contracted method returns must hold its invariant (checked in
that method's proof), and callers rely on it. The members the compiler writes for records and unions
(`Equals`, `GetHashCode`, `ToString`, `CompareTo`, `<Clone>$`, ...) are left alone. Setters stay checked, because `init` and `with` can break an invariant:

```csharp
#nullable enable   // `Interval`, not `Interval?`: see Nullable annotations below

public sealed record Interval
{
    public int Lo { get; }
    public int Hi { get; }
    private Interval(int lo, int hi) { Lo = lo; Hi = hi; }

    public static Interval Create(int lo, int hi)
    {
        Contract.Requires(lo <= hi);
        return new Interval(lo, hi);
    }

    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(Lo <= Hi);
}
```

A positional record (`record Range(int Lo, int Hi)`) can't keep one: its constructor is public and
its properties are `init`, so the prover reports `.ctor` and `set_Lo`. F# unions' invariants are
in the [F# compiler and type rules](#f-compiler-and-type-rules).

## Nullable annotations

With `<Nullable>enable</Nullable>` (or `#nullable enable`), a type without `?` is a promise the
prover keeps both ways. With it, `Create` above needs no `Contract.Ensures(Contract.Result<Interval>() != null)`,
and a spec needs no `Prove.Assume(x is not null)`:

- a parameter typed `Interval` is taken as non-null, and so is a contracted call's `Interval` result;
- a call that may pass null to such a parameter fails (`passes null to ...`), and so does a contracted
  method that may return null from it (`returns null, but its return type ... says it can't`), `null!`
  included;
- an `Interval?` stays nullable: using it without a check fails (`calls get_Lo of null`);
- a non-null object, string or array field in a class must be initialized on every
  normal constructor return. A constructor that omits an assignment is checked
  even without a contract. An object initializer runs after the constructor,
  so initialize these fields inside the constructor or at their declaration.
  Before passing `this` to a contracted method, the constructor must establish
  the non-null fields that method may rely on. The prover also checks individual
  stores for null.

### Elements and fields

For [arrays of records and sealed classes](support.md#arrays-and-spans),
the array and its elements have separate annotations.

| C# | F# | What may be null |
| --- | --- | --- |
| `Line[]` | `Line[]` | Neither the array nor its elements |
| `Line?[]` | <code>(Line &#124; null)[]</code> | Individual elements |
| `Line[]?` | <code>Line[] &#124; null</code> | The array itself |
| `Line?[]?` | <code>(Line &#124; null)[] &#124; null</code> | Both |

The prover assumes the element contract on entry and checks the actual
contents at calls and on normal return. This includes the original array
passed in, even if a write went through another reference. You can fill
a new array one slot at a time. Passing it as `Line[]` with any slot still
null fails the check. See the [invoice example](proofs.md#invoice-lines-as-records).

### Compiler settings

When you select a proof with `--only`, the prover includes the constructors it
relies on in the same assembly. Code outside the proof can still violate an
annotation, for example by storing `null!` in an unchecked method or sharing
`this` before construction finishes.

Oblivious code (no annotations, `#nullable disable`) is handled as before: anything may be null.
F# writes the same annotations for `T | null` when `<Nullable>enable</Nullable>` is on. See
[`tests/csharp/Nullable.cs`](../tests/csharp/Nullable.cs).
