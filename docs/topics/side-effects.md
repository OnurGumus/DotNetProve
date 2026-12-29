# Check purity, determinism and allocations

A method called `GetTotal` shouldn't change the order it reads. A price
calculation should give the same answer twice. A method on a hot path shouldn't
allocate memory. The compiler checks none of this for you. The three checks on
this page do.

| Your promise | Attribute | What it allows |
| --- | --- | --- |
| "Calling this changes nothing." | [`Pure`](#checking-purity) | Reading data that changes over time, so two calls may give different results. |
| "The same arguments always give the same result." | [`Deterministic`](#checking-determinism) | Nothing that `Pure` forbids. It includes the purity check. |
| "This never allocates memory." | [`NoAlloc`](#checking-allocations) | Changing existing data. |

Purity and allocation are separate questions. A method that fills a new array can be pure and
still allocate. A method that updates a caller's counter allocates nothing and
isn't pure. Combine the attributes if you need both promises.

[Run the check](../specs.md#run-the-check) shows the commands to build and check
a project.

## Checking purity

A **pure** method leaves everything that existed before the call as it was. Mark
the method with `PureAttribute` from `System.Diagnostics.Contracts`, which is part
of .NET.

If you use the CLI, define `CONTRACTS_FULL` when you compile. Without it the
compiler drops the attribute and there is nothing to check. See the
[project settings](../specs.md#project-settings).

```csharp
using System.Diagnostics.Contracts;

sealed class Counter
{
    int count;

    [Pure] public int Read() => count;
    [Pure] public int ReadAndAdvance() => ++count;
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

[<Sealed>]
type Counter() =
    let mutable count = 0

    [<Pure>]
    member _.Read() = count

    [<Pure>]
    member _.ReadAndAdvance() =
        count <- count + 1
        count
```

`Read` passes, because it only reads the field. `ReadAndAdvance` fails at the
increment:

```text
FAIL ReadAndAdvance (nint 64): violates [Pure]: writes to pre-existing memory at Counter::ReadAndAdvance ... when this = { count = 0 }
```

"Pre-existing memory" means data that was there before the call, here the
`count` field of the counter.

A pure method may still set up things it creates itself. This function writes to
an array, but the array is new, so nobody else can notice:

```csharp
[Pure]
static int[] Singleton(int n)
{
    var a = new int[1];
    a[0] = n;
    return a;
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

[<Pure>]
let singleton (n: int) =
    let a = Array.zeroCreate<int> 1
    a.[0] <- n
    a
```

### What counts as a side effect

| Action | Allowed in a pure method? |
| --- | --- |
| Write to an input, a field or a supported collection | No |
| Change a value and restore it before returning | No. Every write counts. |
| Write to the console, where the prover [recognizes the call](../support.md#other-limits) | No |
| Read data that can change | Yes, so repeated calls may return different results |
| Fill in a new object or array | Yes |
| Set the object's own fields in its constructor | Yes |
| Set a type's own static fields in its static constructor | Yes |
| Allocate memory | Yes. Add `[NoAlloc]` to forbid it. |

The check finds side effects within the [supported model](../support.md), the set
of operations the prover understands.

### Where you can put the attribute

- On a method. It's checked even if it returns `false` or has no other contracts.
- On a class, which covers the methods declared in it.
- On a property or event, which covers its accessors.

### Calls to other methods

The prover follows helpers whose code it can read inline. A write in a helper
counts against the pure method that called it.

If the called method has a contract of its own, the prover relies on that instead:

- It can infer that the method writes nothing, or use the method's own purity
  promise, which it also checks.
- If the called method's proof fails or is skipped, callers that depend on it
  can't pass.
- If the call may write, and the contract doesn't make its effects clear, the
  purity check is skipped.

[`Prove.Modifies`](arrays.md#array-frame-conditions) states which range of an array
a method may write to. It gives permission. It doesn't say that a write happens. A
verified range that is empty, or that lies within a new array, is fine in a pure
method.

### Automatic purity inference for F# callbacks

This section and the next explain F# purity inference. The C# examples use
LINQ and explicit `[Pure]` annotations to show which operations read or
change data. The `--fsharp-purity` option applies to F#.

When you pass a function to `List.fold`, `List.map` or a similar function, the
prover needs to know whether that function changes anything. For an ordinary fold,
map or predicate you don't have to add an attribute. DotNetProve works it out from
the compiled code, whether the F# compiler inlines a helper or keeps the call.

```csharp
static bool Clears(int limit, int x) => x > limit;
static int Score(int limit, int n, int x) => Clears(limit, x) ? n + 1 : n;

[Prove, NoOverflow]
static bool ListScore(int limit, int[] xs)
{
    int n = xs.Aggregate(0, (count, x) => Score(limit, count, x));
    return 0 <= n && n <= xs.Length;
}
```

<div class="fs-alt"></div>

```fsharp
let clears limit x = x > limit
let score limit n x = if clears limit x then n + 1 else n

[<Prove; NoOverflow>]
let listScore limit (xs: int list) =
    let n = List.fold (score limit) 0 xs
    0 <= n && n <= xs.Length
```

`listScore` counts the numbers above a limit. The spec says that the count is never
negative and never larger than the list. For `limit = 3` and `[1; 5; 9]` the count
is 2, and the list has 3 items. It proves for every limit and every list, in both
Debug and Release builds.

The prover follows direct calls, and checks the actual function value each time a
helper such as `List.fold` invokes it. A function can also **capture** a value, meaning
it uses something defined outside it. That matters here:

- **Reading a captured field** can be safe, even when the field is mutable.
- **Writing to a captured field** changes what later iterations can see. A fold over
  a list of any length stays unresolved if it depends on such a write. In a short
  fold over a concrete list, the prover can run the writes in order.

The [callback examples](../../tests/functions-fsharp/InferredPurity.fs) include a
record query and a function that writes, both passed to the same helper.

Keep these limits in mind:

- The inference applies where the function is used. To check a method's own promise,
  use `[<Pure>]` or the [convention below](#f-purity-by-convention).
- Check overflow and exceptions separately. A helper that only reads can still divide
  by zero.

If a message points at the caller because a helper was inlined, try a separate build
with `-p:Optimize=false` to see the helper's name. Leave `NoInlining` on F# functions
whose signatures describe [ownership](ownership-transfers.md). There the call itself
records a transfer or a loan.

### F# purity by convention

In F#, a function such as `int -> int` often exists only to compute a result. You
can ask the prover to check all such functions without adding attributes:

```sh
dotnet prove MyLibrary.dll --fsharp-purity
```

The option is off by default and applies to the assembly you check. The signature
only decides which functions are checked. The prover still has to verify each one.

| F# signature | Checked by convention |
| --- | --- |
| `int -> int` or `Counter -> bool` | Yes |
| Record instance query `meter.Current()` or computed property `meter.Doubled` | Yes |
| Module function `unit -> int` or `int -> unit -> int` | No |
| `int -> unit` | No |
| `int -> Task<int>`, `int -> ValueTask` or `int -> Async<int>` | No |

The record queries are included because the record itself counts as an input, even
when it has mutable fields. The checker covers instance queries you wrote by hand and
computed getters. It skips:

- members generated by the compiler
- helpers marked with the parameterless `[<OpaqueDeterministic>]` attribute
- other methods without parameters
- functions with a compiled `unit` parameter
- functions that return `unit`, `Task`, `ValueTask` or `Async`, including the generic forms

For an [opaque helper](../reference/fsharp.md#opaque-deterministic-helpers),
callers assume purity, normal return and repeatable results. Their proofs
remain conditional. Add `[<Pure>]` to the helper to check its body for writes.
A spec that names a helper with `[<OpaqueDeterministic("Module::helper")>]`
still gets its own convention check if its signature qualifies.

If a function has a side effect on purpose, mark the function, method or property with
`[<Impure>]` from [Prove.fs](../../annotations/Prove.fs):

```csharp
sealed class Meter
{
    public int Value;
    [Pure] public int Current() => Value;

    public int Take()
    {
        int value = Value;
        Value = 0;
        return value;
    }
}
```

<div class="fs-alt"></div>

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

With `--fsharp-purity`, `Current` is checked and passes. `Take` opts out. If you remove
`[<Impure>]`, `Take` fails with `violates F# purity convention`, because it sets
`Value` to 0.

Opting out doesn't hide the write. A pure function that calls `Take` still has to
account for it. For example, it fails if it calls `Take` on a meter it was given.

An explicit `[<Pure>]` on the method, property or type wins over `[<Impure>]`. Other
contracts and proof attributes still apply.

## Checking determinism

A method can be pure and still surprise you: it changes nothing, but it reads a
setting that someone else changes. Use `[Deterministic]`, or `[<Deterministic>]` in F#,
to check whether mutable static fields, the clock or a generated value can change
the result for the same arguments.

`Deterministic` includes [purity](#checking-purity). You can omit `Pure` even
when callers rely on a contract. For example, the
[`advancingKeepsOld` spec](../../tests/determinism-fsharp/Specs.fs) uses both
the postcondition of `advance` and the guarantee that it preserves the input
record. A failed purity check blocks callers that rely on the contract.

Use the current [C#](../../annotations/Prove.cs) or [F#](../../annotations/Prove.fs)
annotations.

```csharp
public static class Pricing
{
    public static int Offset;

    [Deterministic]
    public static int Price(int n) => n + Offset;
}
```

<div class="fs-alt"></div>

```fsharp
module Pricing

let mutable offset = 0

[<Deterministic>]
let price (n: int) = n + offset
```

`Price` is pure, because it only reads `Offset`. It isn't deterministic:

```text
FAIL Price (nint 64): different results for the same arguments (first call returned 1, second call returned 0) at Pricing::Price when n = 0 (0x0), first call Pricing::Offset = 1 (0x1), second call Pricing::Offset = 0 (0x0)
```

Read it as two calls to `Price(0)`. During the first, the offset is 1 and the result
is 1. During the second, the offset is 0 and the result is 0.

If the offset is really an input, pass it as one. This version proves:

```csharp
[Deterministic]
public static int Price(int n, int offset) => n + offset;
```

<div class="fs-alt"></div>

```fsharp
[<Deterministic>]
let price (n: int) (offset: int) = n + offset
```

### How the comparison works

DotNetProve compares two runs of the compiled body. It uses unknown values in place of
concrete ones, so the comparison covers every input at once.

- Both calls get equal argument values. Each must satisfy the entry conditions on its own.
- A mutable field keeps one value for the whole of a call. `n + Offset - Offset` can
  therefore prove in unchecked arithmetic, the kind that wraps around.
- The model assumes that nothing else writes to the fields while a call runs.

### Clock readings and generated values

```csharp
[Pure, Deterministic]
static long Ticks() => DateTime.UtcNow.Ticks;
```

<div class="fs-alt"></div>

```fsharp
open System
open System.Diagnostics.Contracts

[<Pure; Deterministic>]
let ticks () = DateTime.UtcNow.Ticks
```

```text
FAIL ticks (nint 64): different results for the same arguments (first call returned 1, second call returned 0) at Stable::ticks when first call DateTime.UtcNow = 1, second call DateTime.UtcNow = 0
```

The witness shows what each call read and returned. Dates appear as ticks.
Each read can give a new value, even within one call. Saving a reading in `t` and
returning `t - t` proves deterministic. Subtracting two separate readings of
`Environment.TickCount` can give different answers.

The comparison supports these .NET sources.

- `DateTime.Now`, `DateTime.UtcNow`, `DateTimeOffset.Now` and
  `DateTimeOffset.UtcNow` use the [time model](../reference/fsharp.md#comparing-time-values).
  The model allows every valid tick value and assumes no ordering between reads.
- `Environment.TickCount` can wrap into negative values. The model treats
  `Environment.TickCount64` as nonnegative elapsed milliseconds since startup.
- `Random.Shared.Next()`, `Next(max)` and `Next(min, max)` respect the range
  of the overload. For example, `Next(1)` always returns 0. With `Next(2)`,
  one call can return 0 and the other 1. Each successful draw advances the
  generator and violates purity, even if the method discards the result.
  The checker also reports when two calls can return different results.
  Invalid bounds throw before the draw and get a separate check.
- `Guid.NewGuid()` gives a version 4 GUID. Two generated values may coincide,
  but comparing one with `Guid.Empty` always gives false.

For a decision you need to replay, pass the recorded time, draw or ID as an
argument. Both calls then see the same value.

These static source models apply only to determinism checks. Reads inside quantified
predicates, mappings or constructor replay can still be skipped. A check that
also requires `NoAlloc` needs allocation details these models do not provide.

### Immutable inputs and results

```csharp
sealed record Limits(int? Last);
sealed record Request(int Version);

[Pure, Deterministic]
static bool IsOld(Limits limits, Request request)
{
    Contract.Ensures(limits.Last.HasValue || !Contract.Result<bool>());
    return limits.Last is int last && request.Version <= last;
}

[Prove]
static bool NothingIsOldAtFirst(Request request) =>
    !IsOld(new Limits(null), request);
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

type Limits = { Last: int option }
type Request = { Version: int }

[<Pure; Deterministic>]
let isOld (limits: Limits) (request: Request) : bool =
    Contract.Ensures(limits.Last.IsSome || not (Contract.Result<bool>()))
    match limits.Last with
    | None -> false
    | Some last -> request.Version <= last

[<Prove>]
let nothingIsOldAtFirst (request: Request) =
    not (isOld { Last = None } request)
```

Two requests with `Version = 3` count as the same input even if you deserialize
them separately. When `Last = Some 4`, both calls return true. When `Last = None`,
the postcondition alone tells `nothingIsOldAtFirst` that the answer is false.

The prover shares a symbolic value between the calls. If the code observes
reference identity, for example with `obj.ReferenceEquals` on two record
arguments, the comparison can be skipped. Equal values could have different
sharing arrangements. A newly allocated result can still prove equal by
its fields.

### Injected clocks

For [a handler that takes a TimeProvider](../../tests/validation-fsharp/Composition.fs),
`--check-callers` follows branches that depend on `time.GetUtcNow().Year`.
Each read can produce any valid UTC instant. There is no ordering guarantee.
If the concrete provider is known, the prover follows the override.
Otherwise, proofs and counterexamples depend on the provider returning
normally with a zero offset and no observable writes. The JSON report lists
this assumption as `timeProvider`. A null receiver can still fail.

### What determinism checks support

- Static, non-generic methods and F# module functions.
- Integers (including native integers), Booleans, characters, enums and strings.
  Strings compare by contents and distinguish null from the empty string.
- Immutable F# reference records with supported fields, options, `Result` values, fieldless
  F# unions with generated equality, and F# maps with supported scalar or string
  keys and values. Options compare the case and any present value, including
  nested option parameters. A [`Result` input or return value](../../tests/determinism-fsharp/Specs.fs)
  requires two supported immutable payload types. The check compares the case
  and only its active payload. A returned value can contain a short F# list
  of known length, including a list of immutable records in `Error`. The
  comparison checks length, order and each element. Maps compare bindings, so insertion order can differ.
  Record and option map values, mutable children and recursive records are unsupported.
- Supported time operations on `DateTime`, `TimeSpan` and `DateTimeOffset`.
  Two `DateTimeOffset` values compare by UTC instant. The two calls can
  receive different valid offsets for that instant. Returning `d.UtcTicks`
  is deterministic, while returning `d.Offset.Ticks` can fail. The offset
  of `DateTimeOffset.UtcNow` is always zero.
  Reading `item.At.UtcTicks` leaves an immutable record eligible for this check.
- `Guid` arguments and results compare by value.
- Mutable static fields that hold a single number or Boolean and that the prover can
  model.

A neighboring assembly can affect the immutability check if it reinterprets
record storage through `Unsafe` or `MemoryMarshal`. A parameter constrained
to `struct, Enum` cannot be a record. For a private helper on a non-generic
type the verifier checks the type arguments at its compiled call sites.
An unresolved type argument can still block the proof. The diagnostic names
the helper when it can identify the cast.

An unsupported external call can leave the proof skipped.

When the determinism check is skipped on a method with a contract, DotNetProve
checks the contract and purity again without the comparison. A result ending in
`(contract proved)` lets callers use the postcondition once they meet the
preconditions. The method still reports the skip and the run still fails
for the missing guarantee. Check [the JSON report](../reference/reports.md)
for `contractStatus` and any assumptions inherited by callers.

A caller using [equal results of a recursive string query](recursion.md#reusing-a-recursive-result)
needs the determinism comparison itself to pass. For instance, a method
that tests reference identity can have a proved contract while the caller
that needs equal answers for equal text remains unproved.

You can also get an inconclusive result if a called method's contract, or a loop
invariant (a fact that holds on every pass of a loop), allows more than one result. For
example, a contract that doesn't say what the method returns leaves the result open. A precise
`Contract.Ensures` or a stronger invariant can settle it.

## Checking allocations

Mark a method or constructor with `[NoAlloc]`, or `[<NoAlloc>]` in F#, to check that no
allowed input reaches an allocation. The attribute is in [Prove.cs](../../annotations/Prove.cs)
and [Prove.fs](../../annotations/Prove.fs). Both the CLI and the
[VS Code extension](https://marketplace.visualstudio.com/items?itemName=novian.dotnetprove)
support it.

The method needs no contract and no `[Prove]`. A Boolean method may return `false`. Add
`[Prove]` to require a true result as well.

```csharp
[NoAlloc]
static int ScratchSize(int n)
{
    Contract.Requires(n >= 0 && n <= 8);
    return n <= 8 ? 8 : new byte[n].Length;
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

[<NoAlloc>]
let scratchSize (n: int) =
    Contract.Requires(n >= 0 && n <= 8)
    if n <= 8 then 8 else (Array.zeroCreate<byte> n).Length
```

There is a `new byte[n]` in the code, but no allowed input gets there. The precondition
keeps `n` at 8 or less, so the method always returns 8.

Remove the upper bound, `n <= 8`, from the precondition and the prover finds an input that
does get there:

```text
FAIL ScratchSize (nint 64): allocates: new array at ... when n = 1073741824 (0x40000000)
```

A `Prove.Assume` or `Contract.Assume` at the start of the method limits the input in the
same way. An assumption further down can't excuse an allocation that came before it.

### Calls and allocations

If a helper is followed inline, an allocation in it is reported at the helper's source
line. If a helper is used through its contract, it needs its own `[NoAlloc]` promise. The
prover checks that promise too, even when you select another method with `--only`.

### What counts as an allocation

- Creating an array or a class instance.
- Boxing a value, which wraps a number or struct in an object.
- Known native allocators, such as `NativeMemory.Alloc`, `Marshal.AllocHGlobal` and
  native imports of `malloc`.
- Operations that may allocate, such as joining strings or growing a collection. The
  prover is cautious and counts these as allocations.
- Creating an exception, on the paths that throw. It counts even if a handler catches the
  exception or [`Throws`](exceptions.md#allowing-specific-exceptions) permits it. For
  example, a canceled token's `ThrowIfCancellationRequested()` can allocate an
  `OperationCanceledException`. Rethrowing the same object doesn't count again.

Creating a struct isn't an allocation by itself. The prover checks the struct's constructor.

The check looks at the modeled IL, the instructions the compiler writes into your DLL. It
doesn't cover runtime overhead, optimizations by the JIT (the runtime's own compiler) or
one-time type initialization. Unsupported code can still cause a skip.
