# Write a spec

A **spec** is a static method that makes a claim about your code. You mark it
`[Prove]` and return `true` when the claim holds. It looks like a unit test, but
its parameters stand for every possible value, so DotNetProve either shows that
the claim holds for all of them or gives you values that break it. If it can't
decide, it reports `skipped` or `unknown`, and the claim stays unchecked.

If this is your first spec, do the [tutorial](tutorial/index.md) first. Its
[last step](tutorial/write-a-spec.md) writes one in a few minutes. This page goes
further: a complete example, how to set up a project, how to choose a check and
how to test that a check can fail.

| What do you want to do? | Where to look |
| --- | --- |
| See a complete spec and run it | [C# and F# example](#pricing-example), [run the check](#run-the-check) |
| Set up your own project | [Set up contracts](#set-up-contracts) |
| Pick the right attribute | [Choose a check](#choose-a-check) |
| Check calls to a library that has no contracts | [Argument guards](#argument-guards) |
| Limit the inputs a spec covers | `Prove.Assume`, shown in the examples. Then check for [assumptions that leave no input at all](topics/spec-strength.md#checking-for-vacuous-proofs). |
| Check code that calls a method DotNetProve can't read | [Trust a contract for outside code](topics/trusted-contracts.md) |
| See what a proof takes on trust | [Which assumptions does a proof trust?](topics/assumptions.md) |
| Find mistakes your specs would miss | [Mutation testing](topics/spec-strength.md#checking-spec-strength-with-mutations) and [which guarantees callers need](topics/spec-strength.md#which-guarantees-do-callers-need) |
| Start from code with no specs | [Discover and infer contracts](topics/discover-contracts.md) |
| Check loops, lists, workflows or threads | [Guides](how-to/index.md) |

<a id="c-example"></a>
<a id="f-example"></a>

## Pricing example

A shop gives gold customers 20% off and silver customers 10% off. A discount
must never be larger than the order total.

Copy [Prove.cs](../annotations/Prove.cs) or [Prove.fs](../annotations/Prove.fs)
into the project and apply the [project settings](#set-up-contracts).
In F#, list `Prove.fs` before your spec file in the project.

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

<div class="fs-alt"></div>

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

The F# names begin with a lowercase letter. The code makes three claims:

- `Discount` has a **contract**. `Contract.Requires` says what callers must pass:
  a total of zero or more. `Contract.Ensures` says what they get back: a discount
  between zero and the total. DotNetProve checks the method against it.
- `DiscountNeverExceedsTotal` is a **spec**. It says the same thing from a
  caller's point of view. `Prove.Assume` limits it to totals of zero or more.
- `NegativeTotal` is a spec that is **supposed to fail**. It passes a negative
  total, which the contract doesn't allow. `[ProveFails]` records that you expect
  the failure. It is a test that the contract really does reject bad callers.

### Null values and record comparison

These details apply to the C# record.

The parameter type `Order` already requires a non-null order. For a nullable
`Order?`, use `o is not null` before reading `o.Total`.

Writing `o != null` also works as a null test on many records, but a record can
define its own `Equals`, and then `!=` runs that code. DotNetProve treats
`o != null` as a null test when all of these are true:

- The record is sealed, or internal with a closed hierarchy.
- It has no static constructor.
- Its equality is the one the compiler generated, along its whole base chain.

A member marked `[CompilerGenerated]` is taken as the compiler's.

## Run the check

DotNetProve reads the compiled DLL, so build first. For a project named `Specs`
that targets .NET 10, run these commands in the project directory. They need the
[command-line tool](cli.md).

```sh
dotnet build -c Release
dotnet prove bin/Release/net10.0/Specs.dll
```

The C# project prints three lines. F# uses the lowercase names. Your times and
the failing total can differ.

```text
ok   Discount (nint 64): proved [622 ms]
ok   DiscountNeverExceedsTotal (nint 64): proved (with the contracts of Pricing::Discount) [622 ms]
ok   NegativeTotal (nint 64): fails, as it must: breaks the Requires of Pricing::Discount at Pricing::NegativeTotal IL_0007 when total = -2147483648 (0x80000000) [623 ms]
```

- **`Discount` proved.** Every allowed order gives a discount within the
  contract.
- **`DiscountNeverExceedsTotal` proved** using the contract of `Discount`.
  DotNetProve didn't need to look inside `Discount` again: the contract already
  says that the result is at most the total.
- **`NegativeTotal` fails, as it must.** DotNetProve found a call that breaks the
  precondition, with a total of -2,147,483,648. You said you expected that, so
  the line starts with `ok`.

`nint 64` means the check assumed a 64-bit process. See
[Read a proof result](concepts/proof-results.md) for the other results.

## Choose a check

`[Prove]` checks a claim you write yourself. The other attributes check a
property that has the same meaning for every method, so you put them on the
method itself and write no claim. You can combine several on one method.

| What must hold? | C# | F# |
| --- | --- | --- |
| The spec returns true for every allowed input | `[Prove]` | `[<Prove>]` |
| The method [leaves existing state alone](topics/side-effects.md#checking-purity) | `[Pure]` | `[<Pure>]` |
| The same arguments [give the same result](topics/side-effects.md#checking-determinism) | `[Deterministic]` | `[<Deterministic>]` |
| Two implementations [return the same value](topics/compare-implementations.md) | `[EquivalentTo(nameof(Half))]` | `[<EquivalentTo(nameof half)>]` |
| [Only listed exceptions may escape](topics/exceptions.md#allowing-specific-exceptions) | `[Throws(typeof(T))]` | `[<Throws(typeof<T>)>]` |
| [Every allowed input throws the required type](topics/exceptions.md#requiring-an-exception) | `[MustThrow(typeof(T))]` | `[<MustThrow(typeof<T>)>]` |
| [No modeled exception escapes](topics/exceptions.md#checking-for-exceptions) on allowed inputs | `[NoThrow]` | `[<NoThrow>]` |
| Integer calculations [stay in range](topics/integer-overflow.md) | `[NoOverflow]` | `[<NoOverflow>]` |
| A caller [respects moves and borrowed returns](topics/ownership-transfers.md) | `[CheckOwnership]` | `[<CheckOwnership>]` |
| The method [avoids allocations](topics/side-effects.md#checking-allocations) | `[NoAlloc]` | `[<NoAlloc>]` |

Each attribute checks only its own property. For example, a method that returns a
new array can be pure, because it changes nothing that already existed, and still
fail `[NoAlloc]`, because it allocates. A method that adds one to a counter its
caller passed in can do the reverse.

Some questions need a different kind of spec:

| Question | Attribute | Guide |
| --- | --- | --- |
| Do these rules leave gaps or overlap? | `[DecisionTable]` | [Decision tables](topics/decision-tables.md) |
| Does a retry request a duplicate write or change state? | `[Aggregate]` | [Decisions and folds](business-rules.md#wire-an-aggregate-decision-to-its-fold) |
| Can any sequence of commands break this rule? | `[StateMachine]` | [Workflows](topics/state-machines.md) |
| Can the workflow ever get into this state? | `[Reachable]` | [Finding a reachable state](business-rules.md#finding-a-reachable-state) |
| Can several calls running at once break this rule? | `[ConcurrentProve]` | [Concurrent calls](concurrency.md) |

## Test an expected failure

A check that never fails might not be checking anything. Use `[ProveFails]` on a
spec that should produce a counterexample, as with `NegativeTotal` above. The
run succeeds when the spec fails, and fails if the spec proves.

Give a reason to say which failure you expect. Without one, a spec that breaks for
some unrelated reason would still count.

| Reason | What the checker accepts |
| --- | --- |
| Omitted | Any counterexample |
| `"overflows"` | A failure description that contains this text. Upper and lower case matter. |
| `"n = 5"` | The displayed assignment `n = 5 (0x5)`. It doesn't match `n = 50`. |
| `"skipped: ..."` | A skip for the given reason |

To accept either of two failures, separate them with `|`, as in
`[ProveFails("overflows | returns false")]`. One spec can report several
problems, and every one of them must match at least one alternative.

A few details:

- The checker trims spaces around each alternative and ignores empty ones. A
  reason that is empty altogether never matches.
- Ordinary text is compared with the failure description only. Method locations
  and displayed inputs are left out.
- If the prover answers `unknown` for any part of the spec, the test fails, even
  if another part produced a matching counterexample.

See the [worked examples](self-verification.md#what-makes-an-expected-failure-pass).

## Argument guards

You can check calls to a library that only uses ordinary .NET guards such as
`ArgumentException.ThrowIfNullOrEmpty`. The library needs no proof annotations,
package reference or special build flags. DotNetProve reads each guard as a
precondition: something the caller must make sure of.

Here is the [library used in the cross-assembly test](../tests/ref-base/PathNames.cs).

```csharp
public static bool SameInitial(string source, string destination)
{
    ArgumentException.ThrowIfNullOrEmpty(source);
    ArgumentException.ThrowIfNullOrEmpty(destination);
    return source[0] == destination[0];
}
```

<div class="fs-alt"></div>

```fsharp
module PathNames

open System

let SameInitial (source: string) (destination: string) =
    ArgumentException.ThrowIfNullOrEmpty(source)
    ArgumentException.ThrowIfNullOrEmpty(destination)
    source[0] = destination[0]
```

The guards say that both strings need at least one character, which is why
reading `source[0]` is safe. To check a caller, put a spec in a
[separate project](../tests/reference/Specs.cs).

```csharp
[Prove]
static void ValidNames(string? source, string? destination)
{
    if (!string.IsNullOrEmpty(source) && !string.IsNullOrEmpty(destination))
        PathNames.SameInitial(source, destination);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt using the surrounding guard example"
[<Prove>]
let ValidNames (source: string | null) (destination: string | null) =
    match source, destination with
    | null, _ | _, null | "", _ | _, "" -> ()
    | s, d -> PathNames.SameInitial s d |> ignore
```

The spec returns nothing, so the claim is that it finishes without breaking a
precondition. Both callers rule out null and empty strings. A call
such as `PathNames.SameInitial("source", "")` fails the check for `destination`.

### Check a library in another project

1. Build the specs with a reference to the library.
2. Keep the library DLL beside `Specs.dll`, or pass `--ref path/to/Library.dll`.
   Use the implementation DLL, because the guards live in the method body.
3. Run `dotnet prove Specs.dll`.

DotNetProve checks only the callers that a proof reaches, not every caller of the
library. A guard says what a method needs. If callers should also be able to rely
on what it returns, say so with `Contract.Ensures`.

### Which guards count

Guards become preconditions when they come one after another at the very start of
the method, and each one checks a parameter directly. The parameter name passed
to the guard must be a literal or null.

A guard inside a condition, or on a computed value, isn't a precondition. The
method itself must then be proved safe where that guard runs.

| Guard | Caller must establish |
| --- | --- |
| `ArgumentNullException.ThrowIfNull(x)` (object overload) | `x is not null` |
| `ArgumentException.ThrowIfNullOrEmpty(s)` | `!string.IsNullOrEmpty(s)` |
| `ArgumentOutOfRangeException.ThrowIfNegative(n)` | `n >= 0` |
| `ArgumentOutOfRangeException.ThrowIfZero(n)` | `n != 0` |
| `ArgumentException.ThrowIfNullOrWhiteSpace(s)` | `!string.IsNullOrWhiteSpace(s)` |
| `ArgumentOutOfRangeException.ThrowIfNegativeOrZero(n)` | `n > 0` |
| `ThrowIfLessThan(n, bound)` or `ThrowIfLessThanOrEqual(n, bound)` | `n >= bound` or `n > bound`, respectively |
| `ThrowIfGreaterThan(n, bound)` or `ThrowIfGreaterThanOrEqual(n, bound)` | `n <= bound` or `n < bound`, respectively |
| `ThrowIfEqual(n, bound)` or `ThrowIfNotEqual(n, bound)` | `n != bound` or `n == bound`, respectively |

The numeric guards support signed and unsigned 8-, 16-, 32-, 64-bit and native integers.
A comparison bound can be another parameter or an integer literal.
The supported ZeroCore overloads use the same comparisons.

A direct parameter check like `if (n < 3) throw new ArgumentOutOfRangeException(nameof(n));`
before `Contract.Ensures` runs on entry. The caller must establish `n >= 3`.
This form accepts a single branch that skips the throw, a standard argument
exception and literal string or null constructor arguments.

## Set up contracts

A contract lives on the method it describes. `Contract.Requires` states what
callers must supply. `Contract.Ensures` states what the method promises in return.
DotNetProve also checks the methods with contracts in the assembly.

### NuGet packages for C# and F#

Starting with 0.1.26, SDK projects can reference two development packages
independently. Use the .NET 10 SDK or newer.

```xml
<ItemGroup>
  <PackageReference Include="DotNetProve.Annotations" Version="0.1.26" PrivateAssets="all" />
  <PackageReference Include="DotNetProve.MSBuild" Version="0.1.26" PrivateAssets="all" />
</ItemGroup>
```

**DotNetProve.Annotations** adds the marker source for your language. Remove
the local copy of `Prove.cs` or `Prove.fs` before adding it. The F# file
compiles before your own files. The package adds no runtime assembly.
Keep `PrivateAssets="all"` so library consumers do not inherit the package.

**DotNetProve.MSBuild** lets you run checks in CI with
`dotnet build -c Release -p:Prove=true`. For every build, set
`<Prove>true</Prove>` in the project. With the switch off the target does
nothing. When enabled, it installs the matching tool under the intermediate
directory on first use. Set `DotNetProveNuGetConfig` to a NuGet configuration
file for that install. The target warns if the annotations package version
differs. A separate SDK build under the intermediate directory sets
`ProofBuild=true` and adds `CONTRACTS_FULL`, including for project references.
The proof build inherits command-line properties such as `-p:MyFeature=true`
and keeps symbols supplied with `-p:DefineConstants=...`.
The verifier checks the selected project and reports failures as MSBuild
errors with source locations when symbols are available. The ordinary
assembly keeps its original compilation settings.

Set `DotNetProveArguments` to pass simple space-separated options to the
verifier, for example `<DotNetProveArguments>--no-neighbours</DotNetProveArguments>`.
This disables automatic reference discovery. Check the report for missing
assemblies and skipped checks. Quoting and shell operators are unsupported.

### Project settings

Import `System.Diagnostics.Contracts` in your code, and check that your proof
project's `PropertyGroup` includes these settings. They work for C# and F#.

```xml
<Nullable>enable</Nullable>
<DefineConstants>$(DefineConstants);CONTRACTS_FULL</DefineConstants>
```

- `Nullable` turns on [nullable checking](reference/types-and-nullability.md#nullable-annotations).
  The examples assume that a type written without `?` is never null.
- `CONTRACTS_FULL` keeps the contract calls in the compiled program. Without it,
  the compiler leaves them out and DotNetProve can't see them.

Define `CONTRACTS_FULL` only for the build DotNetProve reads. The
[tutorial](tutorial/index.md#set-up-a-scratch-project) shows how to set it in
Release builds only.

### What a contract asks of callers

At each call a proof reaches, the caller must show that the callee's
preconditions hold. In return, it can use the callee's postconditions.

Suppose a method requires `n >= 2`. Its caller has three choices:

- Use something it already knows, such as an earlier check that `n` is at least 5.
- Handle `n < 2` before the call.
- Declare the same requirement, which passes the obligation on to its own callers.

Proving the method alone says nothing about its callers. Each caller you care
about needs its own check.

### Combining explicit contracts with runtime guards

Guards at the start of a method already count as
[preconditions](#which-guards-count). If you also want to state the precondition
explicitly, put it before the guard.

```csharp
Contract.Requires(!string.IsNullOrEmpty(path));
ArgumentException.ThrowIfNullOrEmpty(path);
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt using the surrounding guard example"
Contract.Requires(not (String.IsNullOrEmpty(path)))
ArgumentException.ThrowIfNullOrEmpty(path)
```

DotNetProve then verifies that the stated precondition is strong enough for the
guard to succeed. For example, `Contract.Requires(path != null)` still allows an
empty string, so the guard would throw and you get a counterexample.

Your ordinary build keeps the guard and leaves out the contract. Test the
exception types, parameter names and validation order there.

Avoid the generic overload `Contract.Requires<TException>`. On modern .NET it
needs the Code Contracts rewriter, even when `CONTRACTS_FULL` is off.
