# Check which exceptions can escape

Can this method throw on input you consider valid? Can it throw something its
callers don't expect? Does your validator really reject every bad value? A
test answers for the inputs you tried. The checks on this page answer for
every input you allow.

An exception **escapes** a method when it leaves the method and reaches the
caller. One that a `catch` block inside the method handles doesn't escape.

## Choose a check

Pick the attribute that matches the promise you want to make:

| Your promise | Attribute | When it fails |
| --- | --- | --- |
| "This never throws." | [`NoThrow`](#checking-for-exceptions) | Some allowed input lets an exception escape. |
| "If this throws, it's one of these types." | [`Throws`](#allowing-specific-exceptions) | Some allowed input lets a different exception escape. |
| "This always rejects these inputs, with this type." | [`MustThrow`](#requiring-an-exception) | Some allowed input returns normally or throws a different type. |

Take a method that computes `100 / n`:

- With `NoThrow`, `n = 0` breaks the promise.
- With `Throws(typeof(DivideByZeroException))`, every `n` is fine. The method
  returns a number or throws the listed type.
- With `MustThrow(typeof(DivideByZeroException))`, `n = 0` is fine and `n = 5`
  breaks the promise, because the method returns 20.

Put each of the three on its own method. A method that carries `MustThrow`
together with one of the others is skipped, as is one with `NoThrow` and
`Throws`. You can combine `NoThrow` with `[Prove]`. The other two don't allow it.

The attributes are in [Prove.cs](../../annotations/Prove.cs) and
[Prove.fs](../../annotations/Prove.fs). Each one selects its method for checking
on its own, so you don't need `[Prove]` as well. The examples use contracts, so
[define `CONTRACTS_FULL`](../specs.md#project-settings) in your proof build.
[Run the check](../specs.md#run-the-check) shows the commands.

The page also covers [canceled tokens](#checking-cancellation) and, for people
who use that SDK, [ZeroCSharp](#exceptions-in-zerocsharp-projects).

## Checking for exceptions

Use `[NoThrow]` on a method or constructor, or `[<NoThrow>]` on an F# function.

Dividing two integers is a good first example, because it can fail in two ways.
The well-known one is a zero divisor. The other is dividing the smallest `int`,
−2147483648, by −1. The answer would be 2147483648, which is one more than an
`int` can hold, so .NET throws an `OverflowException`. These preconditions
exclude both cases:

```csharp
[NoThrow]
static int Divide(int x, int y)
{
    Contract.Requires(y != 0);
    Contract.Requires(x != int.MinValue || y != -1);
    return x / y;
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

[<NoThrow>]
let divide (x: int) (y: int) =
    Contract.Requires(y <> 0)
    Contract.Requires(x <> System.Int32.MinValue || y <> -1)
    x / y
```

This proves. Now remove the second precondition, and the check fails:

```text
FAIL Divide (nint 64): divides MinValue by -1 at ... when x = -2147483648 (0x80000000), y = -1 (0xFFFFFFFF)
```

The end of the line is the input that throws. Ruling out zero wasn't enough.

`NoThrow` says nothing about the result. A Boolean method may return `false`
and still pass. Add `[Prove]` if the result must also be true.

### Guards at the start of the method

A guard such as `ArgumentOutOfRangeException.ThrowIfZero(y)` throws on purpose.
When a [recognized guard](../specs.md#argument-guards) comes first in the
method, `NoThrow` treats it like a precondition. The method can reject zero and
still pass.

The work moves to the callers. Each caller you check must make sure the guard
will succeed before it makes the call.

### What the check looks at

The prover checks explicit `throw` statements, use of null, array bounds,
checked arithmetic and other [modeled operations](../support.md). A modeled
operation is one whose behavior, including its exceptions, the prover knows.

What happens at a call to a helper depends on the helper:

- **No contract.** The prover follows the call and checks the helper's body too.
- **A contract that stands in for the body.** The helper needs its own `[NoThrow]`.
  The prover checks that promise separately. If the promise is missing, your
  method fails, even if the helper is in fact safe. The missing promise is a
  gap in the helper's contract.

A proof covers the modeled exceptions on the inputs you allow. It doesn't cover
running out of a resource such as memory.

Ordinary C# and F# arithmetic wraps around silently instead of throwing, so
`NoThrow` accepts it. Use [NoOverflow](integer-overflow.md) to catch that too.

### Catching exceptions

On .NET, the checks follow ordinary C# `try/catch` and F# `try/with` handlers.
These methods handle division by zero, but dividing −2147483648 by −1 can still
overflow. `Throws` lists the exception that remains:

```csharp
[Throws(typeof(OverflowException))]
static int Partial(int x, int y)
{
    try { return x / y; }
    catch (DivideByZeroException) { return 0; }
}
```

<div class="fs-alt"></div>

```fsharp
open System

[<Throws(typeof<OverflowException>)>]
let partial (x: int) (y: int) =
    try x / y
    with :? DivideByZeroException -> 0
```

Follow three inputs through the method:

| Input | What happens |
| --- | --- |
| `x = 6`, `y = 2` | Returns 3. |
| `x = 6`, `y = 0` | The handler catches the exception and returns 0. |
| `x = -2147483648`, `y = -1` | The handler doesn't match. `OverflowException` escapes, which `Throws` allows. |

Change the annotation to `NoThrow` and the prover reports the third input,
`x = -2147483648` and `y = -1`. Catching `ArithmeticException` handles both
cases, because both exceptions derive from it.

The prover follows these rules:

- An exception goes to the nearest handler that matches, including a handler for
  a base type.
- The handler's own code is checked too: its return value and any new exceptions
  it raises.
- A bare rethrow (`throw;`) keeps the original exception type.
- Writes made before the exception are kept.
- Handlers can catch exceptions from helpers whose bodies the prover follows.
- If a handler returns normally for some input, `MustThrow` fails for that input.

The `--suggest` option can [propose a `Throws` list](discover-contracts.md#discovering-contracts)
for existing code. It counts only exceptions that escape.

These are not supported:

- a call inside the `try` block that the prover represents by its contract
- custom filters, such as C#'s `catch ... when (...)`. The type test that the F#
  compiler generates for a simple pattern such as `:? DivideByZeroException`
  is supported.
- `finally`
- reading a property of the caught exception, such as its message
- handlers in concurrent code

## Allowing specific exceptions

Use `Throws` on a method or constructor that may return normally or throw one of
the exception types you list. Repeat the attribute for each type.

When every pair of integers is allowed, division needs both of its exceptions
on the list:

```csharp
[Throws(typeof(DivideByZeroException)), Throws(typeof(OverflowException))]
static int DivideEither(int x, int y) => x / y;
```

<div class="fs-alt"></div>

```fsharp
open System

[<Throws(typeof<DivideByZeroException>); Throws(typeof<OverflowException>)>]
let divideEither (x: int) (y: int) = x / y
```

Leave one out and the prover finds an input that throws it. Without
`OverflowException` it reports `x = -2147483648` and `y = -1`. Without
`DivideByZeroException` it reports `y = 0`:

```text
FAIL DivideEither (nint 64): throws System.DivideByZeroException outside the [Throws] list at ... when x = 0 (0x0), y = 0 (0x0)
```

Three things to know about the list:

- Types must match exactly. Allowing `ArgumentException` alone still rejects its
  subclass `ArgumentNullException`.
- The list says what may happen. A method that always returns normally also passes.
- The result isn't checked. A Boolean method may return `false`.

### Guards run as code

Unlike `NoThrow`, this check runs recognized argument guards, even when they come
before `Contract.Ensures`. If a leading `ThrowIfNegative(n)` can throw, put
`ArgumentOutOfRangeException` on the list.

Code after an operation runs only if that operation completes. For example, a
checked sum that overflows can't return a value to the caller, so an exception
that would be thrown later, after the sum, doesn't count for that input.

### Postconditions and object invariants

A postcondition (`Contract.Ensures`) must hold whenever the method returns
normally. If evaluating the postcondition itself throws, the check fails, even
if that exception type is on the list.

An [object invariant](type-contracts.md#object-invariants) is a rule about an
object's fields, such as "the balance is never negative". When the method exits
with an allowed exception, the object the method was called on and its arguments
must still satisfy the invariants that apply to them. Two details follow:

- A constructor that fails doesn't need to establish the invariant of the object
  it never finished.
- A handler can repair a broken invariant before the exception leaves the method.

### Calling a helper with a contract

When a helper's contract stands in for its body, mark the helper `NoThrow`, or
give it a `Throws` list whose types are all on the caller's list too. The prover
checks the helper separately.

If the helper lists a type that the caller doesn't, the call isn't proved, even
if this particular input would be safe.

`Throws` and `MustThrow` share the same [model and limits](#what-is-supported).

## Requiring an exception

Use `MustThrow` to check that a method or constructor rejects invalid input. The
usual pattern is a small spec that calls your real validator. Start the spec with
a `Prove.Assume` or `Contract.Requires` that keeps only the inputs that should be
rejected:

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

<div class="fs-alt"></div>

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

The assumption keeps only negative numbers, and the validator throws for every
one of them, so this proves. The validator's argument guards run as part of the
proof.

Widen either assumption to `n <= 0` and the check fails, because zero is
accepted:

```text
FAIL RejectNegative (nint 64): returns normally instead of throwing System.ArgumentOutOfRangeException at ... when n = 0 (0x0)
```

Use separate specs for the inputs that should be accepted and the ones that
should be rejected. A `MustThrow` spec tells you nothing about valid input.

### What counts as the exception

- The type must match exactly. Asking for `ArgumentException` fails when the
  method throws its subclass `ArgumentOutOfRangeException`.
- A different exception that comes first, such as an earlier division by zero,
  fails the check.
- `Environment.FailFast`, which ends the process, and a failed assertion never count.
- If the preconditions contradict each other, no input is left to test. The claim
  stays unproved.
- A failed precondition at a call doesn't count either. It gives no evidence that
  the program would throw when it runs.

### What is supported

The check follows helpers whose bodies it can read, and recognizes these sources
of an exception:

- recognized argument guards
- throwing a common framework exception directly, created with no arguments or
  with strings
- integer division by zero
- checked arithmetic that overflows
- use of a null array
- array and string indexes out of range
- out-of-range arguments to `Substring` and to `IndexOf` with a character

A helper that is represented by its contract needs `NoThrow`. The prover then
knows that the helper returns, and the code after it can throw the exception you
asked for.

Custom exception constructors, [unsupported handlers](#catching-exceptions) and
operations the prover doesn't model can leave the proof unresolved. That means
you have no answer yet, neither a proof nor a counterexample.

For more cases, see the [C#](../../tests/csharp/MustThrow.cs) and
[F#](../../tests/fsharp/MustThrow.fs) regression examples.

## Checking cancellation

What does your method do when its `CancellationToken` is already canceled? Take
a Boolean input and build the token from it. The proof then covers both a
canceled token and one that isn't canceled. This excerpt is from the
[C# tests](../../tests/csharp/Cancellation.cs):

```csharp
[Throws(typeof(OperationCanceledException))]
static void Check(bool cancel) => new CancellationToken(cancel).ThrowIfCancellationRequested();
```

`Check` passes. With `cancel = false` it returns, and with `cancel = true` it
throws the listed type. Marked `NoThrow`, the same call fails for `cancel = true`.

On .NET and in ZeroCSharp, the prover follows:

- `new CancellationToken(cancel)`, `CancellationToken.None` and the default token
- `IsCancellationRequested` and `CanBeCanceled`
- `ThrowIfCancellationRequested()`, which throws `OperationCanceledException` if
  cancellation was requested

Those tokens have a fixed state for the whole check. A checked method can
also take a `CancellationToken` parameter and forward it, including after an
await. Reading that parameter's state leaves the check unresolved because
the source could cancel between reads. A live `CancellationTokenSource`,
registrations, timers and changes made by other tasks are outside the model.

## Exceptions in ZeroCSharp projects

ZeroCSharp is an SDK for building C# and F# programs without the .NET runtime.
If you don't use it, you can skip the rest of this page.

"Zero" below is short for ZeroCSharp. A **target** is what you build for, such as
Linux, WebAssembly or .NET itself. Check each target with its own core library
and SDK references, because the same code can behave differently.

The SDK's `dotnet` target uses .NET handling. On a native target you can
use `Catch.Run` or `Catch.RunAsync`. Each takes a **callback**, the function
to run, and gives you the exception as a value.

### Checking generated Zero handlers

With an SDK that supports `ZeroExceptionHandling`, enabling this option
rewrites synchronous handlers into calls to `Catch.ProtectRegion`. The SDK
keeps the local variables and arguments in a stack frame. For example, if
a method sets a counter to 2 and then throws, the catch sees 2. A generated
finally can update the counter again before a rethrow reaches an outer catch.

Build the native executable first. Give the prover the rewritten assembly
under `obj/Release/zero03/<target>/reflection/`, the target's
`System.Private.CoreLib.dll` with `--corelib`, and its `BflatLib.dll` with
`--ref`. The compiler's original assembly still contains ordinary exception
clauses, which the prover skips on ZeroCore.

The prover checks the generated instructions for each path, including type
tests, writes before a throw, rethrows and finally blocks. It checks that
the SDK forwards the callback and state to the native recovery call and
returns the exception from the same frame. Unrecognized wrapper code
leaves the check open. A proof of a handler's result does not establish
native stack layout, lock release or arena cleanup. Treat checks that need
an escaping frame address or an unsupported callback as unresolved.

#### What a conditional cleanup proof covers

A catch can observe state that outlives the callback. For example, if a
caller already holds a lock, an exception in a second entry must leave the
first entry intact. The prover tracks each entry and its owning recovery
point. It also follows the compiler's monitor flag through the adjacent
`Monitor.Enter` call and the generated finally block.

Before applying these models, the prover checks the compiled SDK code
that saves the recovery frame, closes temporary tickets, restores scratch
storage and unwinds recursive locks. It checks the pool operations when
reading retained capacity and the spawn and drain wrappers for a fiber.
An unrecognized sequence leaves the affected check unresolved. Use the
matching SDK and core library for the rewritten assembly.

A **conditional** result depends on the runtime guarantees
listed in the JSON report under `assumptions` with kind `nativeRuntime`.
Use `--require-unconditional` to reject results that rely on them.

| Operation | What the proof assumes |
| --- | --- |
| `Temporary.Run<T>` with a supported scalar result | Pool allocation succeeds. By default, the runtime promotes a thrown exception before releasing the arena. An isolated unguarded round retains capacity. Guard settings stay fixed. |
| `Arena.Scratch` and `Arena.ScratchOnStack` | The byte allocations fit. One thread restores its buffer, depth and cursor. Equal unguarded thread rounds reuse the first address. Guarded and stack addresses can differ. |
| Lock and monitor entry | Fresh locks have no competing owner. The runtime unwinds abandoned entries, including the internal lock of a fresh `ConcurrentDictionary<int, int>`. |
| One `Fiber.Spawn` immediately followed by `Fiber.Run` | An empty scheduler can start the worker and drain it once. The worker can read the dictionary count and write a captured integer. |

For a fresh `ConcurrentDictionary<int, int>`, check the indexer and `Count`
together. Storing zero creates an entry. Looking up another key throws
`KeyNotFoundException`. In the handler, check that the count still includes
the stored key. The prover checks the SDK wrapper and its lock scope before
applying the ordinary dictionary model. Access from a different recovery
frame stays unresolved.

A single immediately drained worker can branch on the supplied integer and
write a captured integer. Check both the written value and the value left
when the worker skips the write. A second pending worker or a loop in the
worker leaves the check open.

For a synchronous `Temporary.Run` callback, check its scalar return value
and what happens when it throws. A null callback throws
`ArgumentNullException`. For a caught exception, a direct null test on
`Message` can use the fallback string in the ZeroCore getter. This requires
a live exception and message. Text and object identity remain open.

At an idle checkpoint, an unguarded temporary round leaves positive
`Temporary.AsyncHandler.RetainedCapacity` on return or recovery. Check
that `Arena.DebugChecks` is off and `Arena.PageProtection` is `None`.
A guarded round can leave other slots occupied. A branch that skips the
round can leave the pool empty. The same is true of a scratch call alone.
Reading the pool inside a temporary callback stays unresolved.

A scratch callback can take an integral `ref` argument and make one
`AllocSpan<byte>` call with a known positive length. For example,
`ScratchState` in the SDK fixture stores the low byte of its input in a
two-byte span and adds both bytes. The second byte starts at zero even
when the thread reuses an address. The result is `value & 255`.
The storage must fit, including runtime metadata. A reused address
does not extend the span's lifetime.

When a temporary callback throws, the runtime copies the exception into the parent
arena. If the parent runs out of space during the copy, the handler can
receive a reserved `OutOfMemoryException` instead. Add
`--zero-promotion-oom --widths 32,64` to check both outcomes. For example,
a handler that catches only `IndexOutOfRangeException` can let the
replacement exception escape. An enclosing handler can catch it, or
`[Throws(typeof(OutOfMemoryException))]` can allow it to escape the method.
Both handlers see any writes to locals made before the throw.

Both modes check the SDK's promotion, graph copy and allocation code,
including how the runtime reads the method table to locate child references.
Unrecognized code leaves the check unresolved.
The **Zero exception promotion contract** assumes a distinct live parent,
valid object layouts and reference maps, working native copy and cleanup,
and sufficient space by default. With `--zero-promotion-oom`, the runtime
must have a live reserved exception available. The option does not model arbitrary
allocation failures, reserve exhaustion or process termination. It does
not predict which copies fit. The native cleanup test exercises both paths
by running the same callback before, during and after a one-byte parent limit.

Counterexamples also list the native contracts that the check relied on.
For example, a wrong recursion count is refuted under the lock contract.
Check that the runtime satisfies that contract before relying on the result.

An outlined handler shares its caller's lock history. A helper with its own
generated frame has a separate history. The prover skips access to a lock
or dictionary from a different frame and callbacks that would lose resource
changes on return. It also skips address probes inside a live scratch round.
The outer allocation can move the cursor or switch the backing buffer.

The model checks the handler's logic under those conditions. It cannot
establish memory safety, prove the native allocator implements its contract,
or explore competing fiber schedules. Run the native executable separately.
The SDK fixture exercises the cleanup paths and checks that missing hooks
leave the proof open.

### Recovering with Zero Catch.Run

On a target that supports recovery, `Catch.Run` returns null if the callback
succeeds and the exception if it throws. The callback must be synchronous. The
prover follows both paths. A recovered exception can still escape if you throw it
again.

Use a Boolean spec, so you check the result as well as the exception. These
examples use the project's `ProveAttribute` and the Zero SDK's `Catch`:

```csharp
[Prove]
static bool Divide(int divisor)
{
    var error = Catch.Run(() => 100 / divisor, out int result);
    return divisor == 0 ? error is DivideByZeroException && result == 0
                        : error == null && result == 100 / divisor;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the Zero SDK, checked in vscode/test/zero.js"
[<Prove>]
let divide (divisor: int) =
    let mutable result = 0
    let error = Catch.Run(Func<int>(fun () -> 100 / divisor), &result)
    if divisor = 0 then (error :? DivideByZeroException) && result = 0
    else isNull error && result = 100 / divisor
```

With `divisor = 5` there is no error and the result is 20. With `divisor = 0` the
error is a `DivideByZeroException` and the result is 0, the default for an `int`.
If you change `result == 0` to `result != 0` in C#, the check fails and the prover
reports `divisor = 0`.

`Catch.Run` has three forms:

| Form | What you have after a failure |
| --- | --- |
| Function, as above | The error, and the default value as the result. |
| `ref` | The error, and any writes the callback made before it threw. |
| Action | Only the error. |

If calls are nested, the innermost active call recovers the exception.

#### WebAssembly and UEFI

- **SDK 0.25.0 and earlier on WebAssembly** can run the callback but can't recover
  a throw. The prover reports the input that throws, even if you ignore the error.
- **Newer builds on WebAssembly.** The prover looks for the
  `CatchFrames.SupportsWasmExceptions` capability in the selected core library.
  Recovery also needs a host with WebAssembly exception handling (`try_table`).
  Raw WebAssembly traps still escape the module.
- **UEFI.** If the selected runtime could be UEFI, the prover leaves potential
  processor faults, such as a division by zero, unresolved.

A proof for the managed (`dotnet`) target alone leaves the native behavior open.

#### Limits of Catch.Run checks

The callback must be known and synchronous, with a body the prover can read. The
check supports scalar results and state (single values such as numbers and
Booleans), null checks and type tests.

These are outside the model: deferred cleanup, exception properties, concurrency,
and allocation or purity guarantees for `Catch.Run`. `Environment.FailFast` still
fails the check.

### Awaiting Zero Catch.RunAsync

`Catch.RunAsync` does the same for a callback that returns a task. On targets with
recovery, the error can come from the callback itself or from a later step of the
task it returns.

Check it with a static spec that returns a Boolean task. Here `Later` first
gives up its turn with `Task.Yield()`, then throws only for the input 19:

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

<div class="fs-alt"></div>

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

The spec says that you get an `ArgumentException` for 19 and for no other input.
If it returned only `error == null` or `isNull error`, claiming that no error ever
occurs, the counterexample would be `n = 19`.

On WebAssembly this spec fails for every input, because the task can't suspend at
`Task.Yield()`. A callback that returns `Task.CompletedTask` can still succeed.

#### Writing the spec

- Check the whole Zero SDK project, as the
  [VS Code extension](https://marketplace.visualstudio.com/items?itemName=novian.dotnetprove)
  does, so the prover sees the target runtime and the library sources.
- Await the result directly. A synchronous wrapper can instead read `.Result` or
  `.GetAwaiter().GetResult()` immediately.
- If that wrapper might rethrow the returned error, check it with `NoThrow`,
  `Throws` or `MustThrow`. A task that ends with an error and an exception that
  escapes a synchronous method are different claims.
- Put entry assumptions in the task spec itself. If they exclude every input, the
  prover reports `PROVE004`. Assumptions and assertions inside a recovery callback
  aren't part of that check.

#### Limits of Catch.RunAsync checks

The prover follows one chain of known tasks, including `Task.Yield()` and simple
Zero F# `task` expressions, and checks the Boolean result once the chain completes.

The proof doesn't cover scheduling, cleanup, freedom from deadlocks, discarded
tasks, arbitrary awaiters or overlapping tasks.

### Cancellation in ZeroCSharp

A callback can fail in two ways when work is canceled. It can throw, or it can
return a task that is already canceled. The difference matters on WebAssembly.
These examples use `System`, `System.Threading` and `System.Threading.Tasks`.

In the first one, the callback throws if the token is canceled:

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

This proves on Zero targets with recovery. On WebAssembly builds without recovery
it fails with `cancel = true`, because the callback throws.

In the second one, the callback returns a canceled task and throws nothing:

```fsharp no-check reason="Uses the Zero SDK, checked in vscode/test/zero.js"
[<Prove>]
let already () =
    Catch.RunAsync(fun () -> Task.FromCanceled(CancellationToken(true))).Result
        :? TaskCanceledException
```

The returned task is already complete, so `Catch.RunAsync` can read its failure
even on WebAssembly. Awaiting that same task **inside** the callback is different.
That throws `TaskCanceledException` and needs a runtime that supports recovery.

Some details about canceled tasks:

- Zero's `Task.FromCanceled` and `Task.FromCanceled<T>` create a canceled task even
  with `CancellationToken.None`. This rule is specific to the Zero SDK.
- The returned `TaskCanceledException` passes a type test for
  `OperationCanceledException`. A wrapper that rethrows it still needs
  `[Throws(typeof(TaskCanceledException))]`, because exception attributes match
  exact types.
- A Boolean task spec that itself returns a canceled task fails, because it never
  supplies a Boolean result.
