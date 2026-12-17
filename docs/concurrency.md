# Checking concurrent calls

Can two callers both reserve the last item? Use the experimental
`[ConcurrentProve]` check to explore how two, three or four calls
can interleave. State the guarantee as a Boolean expression after all
workers finish. The checker reads the compiled methods and asks Z3 whether
any allowed input and schedule can break that guarantee.

[C#](#c-example) · [F#](#f-example) · [Async workers](#async-workers) · [Symbolic inputs](#symbolic-inputs) · [Deadlocks](#detecting-deadlocks) · [MCP walkthrough](mcp.md#check-a-race-and-its-fix) · [Limits](#what-the-proof-covers)

Start with a consequence you can observe, such as two successful reservations
of the same item or a missing increment. Give the delegates the same object
when the callers share it in production. The checker needs an explicit spec.
It does not scan an assembly for every data race. A proof covers the chosen
property and number of callers under sequential consistency.

## C# example

Include [Prove.cs](../annotations/Prove.cs) in the proof project.

```csharp
sealed class Inventory
{
    public int Stock = 1;

    public bool TryReserve()
    {
        if (Stock <= 0) return false;
        Stock--;
        return true;
    }
}

static class Races
{
    [ConcurrentProve]
    static bool CannotOversell()
    {
        var inventory = new Inventory();
        var (a, b) = Prove.Concurrent(() => inventory.TryReserve(), () => inventory.TryReserve());
        return !(a && b) && inventory.Stock >= 0;
    }
}
```

Worker A is the first delegate. Worker B is the second. The result tuple
keeps that order even when B finishes first. A failing schedule can be read
from left to right.

```text
A reads Stock = 1
A reads Stock = 1
B reads Stock = 1
A writes Stock = 0
A returns true
B reads Stock = 0
B writes Stock = -1
B returns true
```

The first read checks availability. The second belongs to the decrement.
B passes its check before A writes, then decrements the zero that A left.
Checking just the final stock would also miss a different failure in which
both workers read 1 twice and both write 0. Check the return values too.

For methods returning void, pass `Action` delegates and check the final
fields. For example, `Prove.Concurrent(counter.Increment, counter.Increment)`
can expose a lost update if both calls read the old count before either writes.

## Three and four workers

The number of delegates passed to `Prove.Concurrent` sets the worker count.
Each call checks exactly that many invocations. A, B, C and D refer to the
delegates in argument order. Results keep that order even when D finishes first.

Consider a connection pool with two slots. Its
[`TryConnect` method](../tests/concurrency/Workers.cs) checks the count and
then increments it atomically.

```csharp
public bool TryConnect()
{
    if (Active >= 2) return false;
    Interlocked.Increment(ref Active);
    return true;
}
```

Starting with an empty pool, `TwoConnections` proves that two callers
cannot exceed the limit. Add a third caller to test contention for the
last slot.

```csharp
[ConcurrentProve]
static bool ThreeConnections()
{
    var pool = new Pool();
    var (a, b, c) = Prove.Concurrent(pool.TryConnect, pool.TryConnect, pool.TryConnect);
    return pool.Active <= 2;
}
```

A connects first. B and C both read 1 before either increments. B raises
the count to 2 and C raises it to 3. All three return true. The atomic
increment preserves both updates, but the earlier capacity check can go stale.

The [locked version](../tests/concurrency/Workers.cs) holds one monitor
across the check and increment. These tests also verify that exactly
two callers succeed.

| Callers | Separate check and increment | Both operations under the same lock |
| --- | --- | --- |
| 3 | `ThreeConnections` finds an overbooking | `ThreeLocked` proves both properties |
| 4 | `FourConnections` finds an overbooking | `FourLocked` proves both properties |

In F#, use `Action` for workers returning unit or `Func` for workers
returning values. The [F# examples](../tests/concurrency-fsharp/Races.fs)
include four atomic increments on the same counter.

```fsharp no-check reason="Uses worker types from tests/concurrency-fsharp/Races.fs"
[<ConcurrentProve>]
let fourAtomic () =
    let c = Counter()
    Prove.Concurrent(Action(c.Atomic), Action(c.Atomic), Action(c.Atomic), Action(c.Atomic))
    c.Value = 4
```

## Async workers

Use `Prove.ConcurrentAsync` to check two to four task-returning delegates.
Keep the spec synchronous and Boolean. The proof marker joins all the
workers and gives the spec their results in argument order. Like
`Prove.Concurrent`, it throws if called at runtime.

In the [C# example](../tests/concurrency/Async.cs), each worker saves
the same counter before yielding. Its local value survives suspension,
even when another worker changes the counter.

```csharp
public async Task Increment()
{
    int old = Count;
    await Task.Yield();
    Count = old + 1;
}
```

```csharp
[ConcurrentProve]
static bool AsyncLostUpdate()
{
    var c = new AsyncCounter();
    Prove.ConcurrentAsync(c.Increment, c.Increment);
    return c.Count == 2;
}
```

A failing schedule shows the moment each continuation becomes active.

```text
A reads Count = 0
A awaits Task.Yield
A resumes
B reads Count = 0
B awaits Task.Yield
B resumes
A writes Count = 1
B writes Count = 1
```

Resuming A does not give it exclusive access to the counter. B can read
the old count before A writes. In `AsyncAtomic`, the worker yields first,
then performs the whole update with `Interlocked.Increment`.

```csharp
public async Task<int> Atomic()
{
    await Task.Yield();
    return Interlocked.Increment(ref Count);
}

[ConcurrentProve]
static bool AsyncAtomic()
{
    var c = new AsyncCounter();
    var (a, b) = Prove.ConcurrentAsync(c.Atomic, c.Atomic);
    return c.Count == 2 && a != b;
}
```

Both specs start at zero and require the count to reach two. The atomic
version also checks that the callers receive distinct values. The
[F# tests](../tests/concurrency-fsharp/Races.fs) exercise the same race
and fix using `task { ... }` and `System.Func`.

```fsharp no-check reason="Uses worker types from tests/concurrency-fsharp/Races.fs"
[<ConcurrentProve>]
let asyncAtomic () =
    let c = AsyncCounter()
    let struct (a, b) =
        Prove.ConcurrentAsync(Func<Task<int>>(c.Atomic), Func<Task<int>>(c.Atomic))
    c.Count = 2 && a <> b
```

### Async coverage

- Each worker may start independently. Shared events can interleave
  before the first await and after resumption. Dispatch restores private
  state, so the checker can show an immediate resumption and still explore
  every ordering of the next shared operation. The trace gives one such
  ordering without assigning times to the events.
- Pass delegates returning `Task` for a join without values. For a result
  tuple use `Task<int>`, `Task<bool>` or F# `Task<unit>`. Supported
  workers can use the same symbolic inputs as synchronous workers.
- The checker follows the compiler-generated state machine for
  `await Task.Yield()`. It models `Task.CompletedTask` and supported
  `Task.FromResult` calls as already complete. A C# child task can be
  awaited directly when the checker recognizes the compiler's await
  pattern. The suspension and `GetResult` must use the tested awaiter.
  Manually probing a child's `IsCompleted` and then awaiting a different
  task is unsupported. Compare `AsyncNestedResult` and `AsyncProbeThenYield`.
- A lock can protect an update after a yield. Holding a monitor across
  suspension, starting overlapping child tasks, timers, external I/O,
  cancellation, custom awaiters, `async void` and arbitrary task schedulers
  fall outside the supported model. Unsupported code produces a skip.
  A proof makes no timing, fairness or synchronization-context guarantee.

## Symbolic inputs

Use `int` and `bool` parameters to vary the starting state and the arguments
passed to each worker. Place `Prove.Assume` calls at the start of the spec.
For example, [these C# tests](../tests/concurrency/Symbolic.cs) allow any
nonnegative 32-bit balance and any two positive 32-bit withdrawal amounts.

```csharp
[ConcurrentProve]
static bool CannotOverdraw(int balance, int amountA, int amountB)
{
    Prove.Assume(balance >= 0);
    Prove.Assume(amountA > 0);
    Prove.Assume(amountB > 0);
    var account = new Account(balance);
    var (a, b) = Prove.Concurrent(
        () => account.Withdraw(amountA),
        () => account.Withdraw(amountB));
    return account.Balance >= 0
        && account.Balance == (long)balance - (a ? amountA : 0) - (b ? amountB : 0);
}
```

`Withdraw` checks the balance, then subtracts the amount if it fits.
The postcondition uses a 64-bit calculation so that even two successful
withdrawals from a small balance cannot wrap the expected value.
It also catches a lost update when both withdrawals report success but
the balance reflects just one.

One counterexample has `balance = 1, amountA = 1, amountB = 1`.
Both callers see enough money. A writes 0, then B reads 0 for the
subtraction and writes −1. The arguments and schedule come from the
same solver model.

`CannotOverdrawLocked` calls `WithdrawLocked` instead. It takes the
account's lock around the whole call to `Withdraw`. With the same input
domain and postcondition, the checker reports
`proved (all allowed inputs, all interleavings, 2 workers, sequential consistency)`.

The [F# tests](../tests/concurrency-fsharp/Races.fs) check both variants too.
Here is the locked version.

```fsharp no-check reason="Uses worker types from tests/concurrency-fsharp/Races.fs"
[<ConcurrentProve>]
let cannotOverdrawLocked (balance: int) (amountA: int) (amountB: int) =
    Prove.Assume(balance >= 0)
    Prove.Assume(amountA > 0)
    Prove.Assume(amountB > 0)
    let account = Account(balance)
    let struct (a, b) = Prove.Concurrent(
        Func<bool>(fun () -> account.WithdrawLocked(amountA)),
        Func<bool>(fun () -> account.WithdrawLocked(amountB)))
    account.Balance >= 0 &&
        int64 account.Balance = int64 balance - (if a then int64 amountA else 0L) - (if b then int64 amountB else 0L)
```

## Verifying a fix

The [counter tests](../tests/concurrency/Races.cs) start with `Stock = 1`.
Two increments must leave it at 3. Keep the same postcondition when you
change the implementation.

| Worker body | Result |
| --- | --- |
| `Stock++` | Both workers can read 1 and write 2. |
| `Interlocked.Increment(ref Stock)` | Proved for both orders of the atomic updates. |
| `lock (this) Stock++` | Proved because both workers acquire the same monitor. |

An atomic update only protects the operation itself. For instance, both
workers can get past `if (Count != 0) return false` before either calls
`Interlocked.Increment`. The [synchronization tests](../tests/concurrency/Synchronization.cs)
show two ways to protect a claim. `LockedClaim` holds a single lock across
the check and the update. `CompareExchangeOnce` uses the previous value
returned by `CompareExchange` to tell which worker won.

```csharp
[ConcurrentProve]
static bool CompareExchangeOnce()
{
    var c = new SharedCounter();
    var (a, b) = Prove.Concurrent(c.CompareExchange, c.CompareExchange);
    return c.Count == 1 && (a == 0 && b == 1 || a == 1 && b == 0);
}
```

Here `Count` starts at zero. Each worker calls
`Interlocked.CompareExchange(ref Count, 1, 0)`. The [F# example](../tests/concurrency-fsharp/Races.fs)
converts the previous value to a Boolean with `Interlocked.CompareExchange(&count, 1, 0) = 0`.

## Detecting deadlocks

A monitor wait cycle fails the check even when other workers can still
run or the postcondition holds on every completed run. In `OppositeOrder`, worker A locks `Left` then
`Right`, and B locks `Right` then `Left`. The checker reports the two waiting
sites and the acquisitions that led to the cycle.

```text
A enters lock #1 (Left)
B enters lock #2 (Right)
A waits for lock #2 (Right) held by B
B waits for lock #1 (Left) held by A
```

`ConsistentOrder` proves the same final count when both workers acquire
`Left` first. The checker tracks object identity and reentrant acquisition
depth. Two fields can refer to the same monitor. Two distinct objects
protecting the same counter still allow a lost update. A failed
`TryEnter` lets the worker continue and is never a blocking wait.

Lock order can also depend on arguments. In
[`DeadlockIfReversed`](../tests/concurrency/Symbolic.cs), worker B reverses
the order only when `key == 42 && reverse`. The reported cycle includes
`key = 42, reverse = true`. Restricting those inputs is valid only if the
caller guarantees that restriction. To fix the implementation for all
inputs, `SharedOrder` makes both workers choose the same order from the
same arguments. For `key = 42, reverse = true`, both acquire `Right` first.

The [four-worker tests](../tests/concurrency/Workers.cs) also cover longer
cycles. In `FourCycle` each worker holds one monitor and waits for the next.

```text
A waits for lock #2 (Two) held by B
B waits for lock #3 (Three) held by C
C waits for lock #4 (Four) held by D
D waits for lock #1 (One) held by A
```

`FourOrdered` reverses D's acquisition order to take One before Four.
All four workers now acquire monitors in increasing order and the check
passes. In `PartialCycle`, the checker reports just B and C when they
deadlock, even though D can still increment its counter.

### Supported synchronization

- The signed 32-bit instance-field overloads of `Interlocked.Increment`,
  `Decrement`, `Add`, `Exchange`, `CompareExchange`, `And` and `Or` each
  run in one step. Argument evaluation happens before that step. The first
  three return the new value. The other operations return the previous value.
- C# `lock` on an object, F# `lock`, `Monitor.Enter`, immediate
  `Monitor.TryEnter`, `Monitor.Exit` and `Monitor.IsEntered` are supported.
  The `ref bool` overloads require a local flag with a known value. Normal
  exits run the applicable `finally` blocks, including nested releases.
- A worker must release all its monitors before it returns. A null monitor,
  an initially true `lockTaken` or an exit by a non-owner fails the check.
  A deadlock needs a feasible schedule. An unreachable cycle cannot refute
  a proof.
- Timed waits, `Monitor.Wait`, `Pulse`, `System.Threading.Lock` scopes,
  exception handlers that catch errors, and other synchronization APIs
  are outside this model. The check makes no fairness or starvation guarantee.

## Checking write order

The [publication examples](../tests/concurrency/Races.cs) use the same object
in both workers. One worker publishes a value. The other checks that once
`Claimed` is true, it can read the updated stock. Initially `Claimed` is
false and `Stock` is 1.

| Writer order | Result under sequential consistency |
| --- | --- |
| `Stock = 2` then `Claimed = true` | `PublicationOrder` proves the reader sees 2 if it sees the flag. |
| `Claimed = true` then `Stock = 2` | `EarlyPublication` finds a reader that sees the flag followed by 1. |

The proof of `PublicationOrder` depends on sequential consistency. It cannot justify
publishing data without synchronization on the CLR.

## F# example

Compile [Prove.fs](../annotations/Prove.fs) first. Use `System.Func` for
workers with return values and `System.Action` for workers returning unit.

```fsharp
module Races

open System

type Inventory() =
    let mutable stock = 1
    member _.Stock = stock
    member _.TryReserve() =
        if stock <= 0 then false
        else
            stock <- stock - 1
            true

[<ConcurrentProve>]
let cannotOversell () =
    let inventory = Inventory()
    let struct (a, b) = Prove.Concurrent(Func<bool>(inventory.TryReserve), Func<bool>(inventory.TryReserve))
    not (a && b) && inventory.Stock >= 0
```

A passing control gives each caller its own inventory. That changes which
objects are shared and leaves the original shared-inventory bug unresolved.

```fsharp no-check reason="Uses worker types from tests/concurrency-fsharp/Races.fs"
[<ConcurrentProve>]
let separateObjects () =
    let a = Inventory()
    let b = Inventory()
    let struct (x, y) = Prove.Concurrent(Func<bool>(a.TryReserve), Func<bool>(b.TryReserve))
    x && y && a.Stock = 0 && b.Stock = 0
```

## Run the fixtures

From the repository root, build the [C#](../tests/concurrency/Races.cs)
and [F#](../tests/concurrency-fsharp/Races.fs) examples. Use the matching
checkout and [configure Z3](cli.md#run-from-source).

```sh
dotnet build tests/concurrency -c Release
dotnet build tests/concurrency-fsharp -c Release
dotnet run -c Release --project src/DotNetProve -- tests/concurrency/bin/Release/net10.0/Specs.dll --only CannotOversell
dotnet run -c Release --project src/DotNetProve -- tests/concurrency-fsharp/bin/Release/net10.0/Specs.dll --only separateObjects
```

The C# spec `CannotOversell` shares one inventory between two workers.
Expect a failing schedule and exit code 1. The F# spec `separateObjects`
gives each worker a different inventory. Expect
`proved (all interleavings, 2 workers, sequential consistency)`.
Use `--only OppositeOrder` and `--only ConsistentOrder` on the C# assembly
to compare a deadlock with the corrected lock order. Use
`--only ThreeConnections` and `--only ThreeLocked` to compare the pool
implementations, or `--only FourCycle` and `--only FourOrdered` to check
four monitors. Compare `--only AsyncLostUpdate` with `--only AsyncAtomic`
in C#, or `--only asyncLostUpdate` with `--only asyncAtomic` in F#.
For four C# workers, `--only AsyncFourLost` shows how two workers can both
read 2 and write 3. The atomic version, `--only AsyncFour`, proves that
the counter reaches 4.

Both full fixtures contain intentional failures. The marker throws if
invoked at runtime. Automatic `--replay` skips concurrent schedules.

## Reducing the number of schedules

Two workers with ten shared events each have 184,756 possible interleavings.
The scheduler uses two optimizations automatically for every supported
worker count. Both preserve the claim under sequential consistency.

### Independent events

**Partial-order reduction** avoids repeating independent events in every
order. Two reads commute. So do accesses to disjoint fields or objects,
including supported atomic updates. The checker compares resolved object
identities and byte ranges. It treats monitor operations conservatively.

An independent pair can still lead to a race later. In
[`LateConflict`](../tests/concurrency/Reduction.cs), A reads `X` while B
increments `Y` and then writes `X`. A's read commutes with both accesses
to `Y`. A sleep set lets B advance past those accesses while deferring A.
The checker still finds the schedule where B writes `X = 1` before A reads it.

### Repeated states

**Exact state merging** lets the checker reuse the remaining work when
two schedules reach the same state. The symbolic memory, path condition,
worker stacks and locals, saved async fields, return values, lock ownership,
pending releases and deferred work must agree. The checker keeps one history
for diagnostics. In `FirstTicket`, two atomic increments always leave 2
in the counter, but either worker can get ticket 1. Both outcomes matter.

| [C# example](../tests/concurrency/Reduction.cs) | With reductions | Without reductions |
| --- | --- | --- |
| `IndependentFields` increments two different fields five times each | Proved | Exploration limit |
| `SharedAtomic` performs ten atomic increments per worker on one field | Proved | Exploration limit |
| `BeyondBudget` interleaves atomic increments and decrements | Exploration limit | Exploration limit |

The last example produces different symbolic expressions for the same
arithmetic result. Exact merging can miss such equivalences. A skipped
check remains unresolved. For a diagnostic comparison, set
`DOTNETPROVE_CONCURRENT_REDUCTION=0` to run the original enumeration
with the same limits. The [regression tests](../tests/concurrency-enumeration.py)
also compare the two modes against independently enumerated outcomes.

## What the proof covers

- Use one direct `Prove.Concurrent` or `Prove.ConcurrentAsync` call in a
  static, non-generic Boolean spec with zero or more `int` or `bool`
  parameters. Construct the objects before the call. Pass two to four
  parameterless delegates. For synchronous workers, all must return void
  or each must return `bool` or `int`. See [async coverage](#async-coverage)
  for task-returning workers.
- Leading assumptions define the input domain. Contradictory preconditions
  are an error. Assumptions in workers or after the call are unsupported
  because they could hide a failing schedule.

### Execution model

- The model assumes **sequential consistency**. Each compiled read or write
  of an instance `int` or `bool` field is one atomic event. Each worker's
  events stay in program order. A read sees the most recent write in that
  order across all workers. Local arithmetic, comparisons, forward
  branches and supported helper calls keep separate stacks and locals.
- The checker verifies the postcondition and checks for deadlocks and supported runtime errors.
  A passing check covers every allowed input and every supported
  interleaving for the exact worker count and setup in the spec.
  It does not establish the absence of conflicting accesses, safety on
  weaker memory models, or safety with additional callers.

### Limits on worker code

- Keep worker code small. Shared statics, writes to captured locals, loops,
  recursion and contract summaries are outside this model.
  Reference fields used as gates must have a fixed identity during the run.
- The exploration budget is 20,000 scheduler steps and 512 completed
  paths per check after reduction, including symbolic branches. Exceeding either limit
  skips the check. A skip, timeout or unknown answer leaves safety open.
  The diagnostic shows one schedule per distinct failure.
