# Checking concurrent calls

One item is left in stock and two customers click "reserve" at the same
moment. Can both of them get it? A unit test rarely answers this, because the
bug appears only when the two calls overlap in an unlucky way.

The `[ConcurrentProve]` check tries every way that two, three or four calls can
overlap. If one of them breaks your rule, you get that exact order of events.
If there are too many orders to finish, the check is skipped and your question stays
open. The check is experimental.

This page starts with one race and reads its failure line by line. After that,
go to the part you need:

| You want to | Read |
| --- | --- |
| Confirm that a lock or an atomic operation fixes a race | [Verifying a fix](#verifying-a-fix) |
| Check more than two callers | [Three and four workers](#three-and-four-workers) |
| Cover every starting value and argument | [Symbolic inputs](#symbolic-inputs) |
| Check methods that `await` | [Async workers](#async-workers) |
| Find locks taken in conflicting orders | [Detecting deadlocks](#detecting-deadlocks) |
| Let an AI agent run the check | [MCP walkthrough](mcp.md#check-a-race-and-its-fix) |
| Know exactly what a pass means, and what is unsupported | [What the proof covers](#what-the-proof-covers) |

If you haven't written a spec before, do the [tutorial](tutorial/index.md)
first.

## How the check works

You write a spec that creates some objects, hands two to four calls to
`Prove.Concurrent`, and returns `true` if the outcome is acceptable. The spec
looks at the outcome after all the calls have finished. DotNetProve reads the
compiled methods and asks the Z3 solver whether any allowed input and any order
of events can make the spec return `false`.

These words appear in the results and on the rest of this page:

| Word | Meaning |
| --- | --- |
| Worker | One of the overlapping calls. You pass each one as a delegate. Workers are named A, B, C and D, in argument order. |
| Shared field | A field of an object that more than one worker uses. |
| Schedule | One particular order in which the workers' steps happen, such as "A reads, B reads, A writes, B writes". |
| Interleaving | Another word for such an order: the steps of the workers mixed together, with each worker's own steps still in sequence. |
| Race | A bug that shows up in some interleavings and not in others. |
| Atomic | Happens as one step. No other worker can act in the middle of it. |
| Sequential consistency | The simplified view of memory that the check uses, described next. |

**Sequential consistency** means that all reads and writes happen one at a
time, in a single order that every worker agrees on. Each worker's steps stay in
the order its compiled code has them, and a read always sees the latest write.
Real .NET code runs under weaker rules: without synchronization, one thread may
see another thread's writes late or in a different order. A proof here doesn't
cover that. See [checking write order](#checking-write-order) for an example
where it matters.

<a id="c-example"></a>

## Two callers, one item

This inventory starts with one item. The spec `CannotOversell` lets two workers
reserve from it. To try it in your own project, include
[Prove.cs](../annotations/Prove.cs) for C#, or compile
[Prove.fs](../annotations/Prove.fs) before this file for F#.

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

<div class="fs-alt"></div>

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

The rule in the last line has two parts. `!(a && b)` says that the two calls
must not both succeed. `inventory.Stock >= 0` says that the stock never ends up
negative. `a` and `b` are the return values of the first and second delegate.
They keep that order even when B finishes first.

### Read the failing schedule

The check fails, because `TryReserve` has a race. The report prints the schedule
on one line, to be read from left to right. Here it is with one step per line.
In F# the field is called `stock`, so the report says `stock` too.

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

`Stock--` looks like one operation, but it compiles to a read followed by a
write. That is why each worker reads the stock twice: once for the check
`Stock <= 0`, and once for the decrement.

| Step | What is happening | Stock afterwards |
| --- | --- | --- |
| A reads 1 | A runs its check. There is an item, so A goes on. | 1 |
| A reads 1 | A begins `Stock--`. It has read 1 and has yet to write 0. | 1 |
| B reads 1 | B runs its check. A hasn't written anything, so B still sees an item and goes on. | 1 |
| A writes 0 | A finishes its decrement. | 0 |
| A returns true | The first customer has the item. | 0 |
| B reads 0 | B begins `Stock--`. It passed its check earlier and doesn't check again. | 0 |
| B writes −1 | B finishes its decrement. | −1 |
| B returns true | The second customer has the same item. | −1 |

Both parts of the rule are broken: both calls returned `true`, and the stock is
−1.

This isn't the only way to fail. If both workers read 1 for their check and
again for their decrement, then both write 0. The final stock of 0 looks
correct, yet both customers were told they have the item. A rule about the
final stock alone would miss that failure, so check the return values too.

### Choose what to check

Start from a consequence you could observe, such as two successful reservations
of the same item, or an increment that goes missing. The check needs a spec
that states it. It does not scan an assembly for every data race.

If the callers share an object in production, give the delegates the same
object. The next spec passes, but only because each caller has its own
inventory:

```csharp
[ConcurrentProve]
static bool SeparateObjects()
{
    var a = new Inventory();
    var b = new Inventory();
    var results = Prove.Concurrent(a.TryReserve, b.TryReserve);
    return results.Item1 && results.Item2 && a.Stock == 0 && b.Stock == 0;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses worker types from tests/concurrency-fsharp/Races.fs"
[<ConcurrentProve>]
let separateObjects () =
    let a = Inventory()
    let b = Inventory()
    let struct (x, y) = Prove.Concurrent(Func<bool>(a.TryReserve), Func<bool>(b.TryReserve))
    x && y && a.Stock = 0 && b.Stock = 0
```

A spec like this is a useful control: it shows that the setup can pass. It says
nothing about the shared inventory, where the bug is still there.

### Methods that return nothing

For methods returning `void`, pass `Action` delegates and check the final
fields. For example, `Prove.Concurrent(counter.Increment, counter.Increment)`
can expose a **lost update**: both calls read the old count before either one
writes, so two increments raise the count by only one.

## Run the examples

You need a clone of the repository, the .NET 10 SDK and Z3.
[Run from source](cli.md#run-from-source) shows how to set them up. The
examples are in [C#](../tests/concurrency/Races.cs) and
[F#](../tests/concurrency-fsharp/Races.fs). Run these commands from the
repository root. They build the prover from the same checkout as the examples,
so the versions match.

```sh
dotnet build tests/concurrency -c Release
dotnet build tests/concurrency-fsharp -c Release
dotnet run -c Release --project src/DotNetProve -- tests/concurrency/bin/Release/net10.0/Specs.dll --only CannotOversell
dotnet run -c Release --project src/DotNetProve -- tests/concurrency-fsharp/bin/Release/net10.0/Specs.dll --only separateObjects
```

`--only` picks one spec by name. The first check is the race above. It prints
`FAIL` with the schedule, and exits with code 1. The second gives each worker a
different inventory and passes. Look for this text:

```text
proved (all interleavings, 2 workers, sequential consistency)
```

Change the name after `--only` to compare a bug with its fix:

| Project | Fails | Passes | What it shows |
| --- | --- | --- | --- |
| C# | `OppositeOrder` | `ConsistentOrder` | A deadlock and the corrected lock order |
| C# | `ThreeConnections` | `ThreeLocked` | Two versions of a connection pool |
| C# | `FourCycle` | `FourOrdered` | Four workers and four locks |
| C# | `AsyncLostUpdate` | `AsyncAtomic` | An update that is lost across an `await` |
| F# | `asyncLostUpdate` | `asyncAtomic` | The same, with `task { ... }` |
| C# | `AsyncFourLost` | `AsyncFour` | Four async workers |

In `AsyncFourLost`, two of the workers both read 2 and both write 3. In
`AsyncFour` the increments are atomic, and the proof shows that the counter
reaches 4.

Use `--only` with these projects. Both contain specs that fail on purpose.

`Prove.Concurrent` is a marker for the prover and doesn't run your code. If you
call the spec as ordinary code, it throws. For the same reason, the
[`--replay` option](topics/replay.md), which runs a counterexample against the
real code, skips concurrent schedules.

## Verifying a fix

When you fix a race, change the implementation and keep the rule as it was.
Otherwise you can't tell whether the code got better or the rule got weaker.

The [counter tests](../tests/concurrency/Races.cs) start with `Stock = 1`, so two
increments must leave it at 3. Here are three ways to write the increment:

| Worker body | Result |
| --- | --- |
| `Stock++` | Fails. Both workers can read 1 and write 2. |
| `Interlocked.Increment(ref Stock)` | Proved for both orders of the atomic updates. |
| `lock (this) Stock++` | Proved because both workers acquire the same monitor. |

A **monitor** is the lock that belongs to an object. `lock (x)` in C# and
`lock x` in F# acquire the monitor of `x`.

### Protect the check as well as the update

An atomic update protects only the operation itself. If the code first checks a
value and then updates it, another worker can act in between. Compare these two
methods from the [synchronization tests](../tests/concurrency/Synchronization.cs),
where `Count` starts at zero and only one caller should succeed. The
examples below use `System` and `System.Threading`.

```csharp
public bool ClaimUnderLock()
{
    lock (Left)
    {
        if (Count != 0) return false;
        Count++;
        return true;
    }
}

public bool CheckThenIncrement()
{
    if (Count != 0) return false;
    Interlocked.Increment(ref Count);
    return true;
}
```

<div class="fs-alt"></div>

```fsharp
open System.Threading

type SharedCounter() =
    let left = obj()
    let mutable count = 0

    member _.ClaimUnderLock() =
        lock left (fun () ->
            if count <> 0 then false
            else
                count <- count + 1
                true)

    member _.CheckThenIncrement() =
        if count <> 0 then false
        else
            Interlocked.Increment(&count) |> ignore
            true
```

`CheckThenIncrement` fails. Both workers can get past
`if (Count != 0) return false` before either one calls `Interlocked.Increment`.
`ClaimUnderLock` passes, in the spec `LockedClaim`, because it holds a single
lock across the check and the update.

The other fix is to check and update in one atomic step. Each worker in the
next spec calls `Interlocked.CompareExchange(ref Count, 1, 0)`. That writes 1 if
`Count` is 0, and returns the previous value either way. The worker that gets 0
back is the winner. This spec is proved.

```csharp
[ConcurrentProve]
static bool CompareExchangeOnce()
{
    var c = new SharedCounter();
    var (a, b) = Prove.Concurrent(c.CompareExchange, c.CompareExchange);
    return c.Count == 1 && (a == 0 && b == 1 || a == 1 && b == 0);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt using the surrounding worker types and System delegates"
[<ConcurrentProve>]
let claimOnce () =
    let c = Counter()
    let struct (a, b) = Prove.Concurrent(Func<bool>(c.Claim), Func<bool>(c.Claim))
    a <> b && c.Value = 1
```

The [F# example](../tests/concurrency-fsharp/Races.fs) uses `Counter.Claim`,
which returns `Interlocked.CompareExchange(&count, 1, 0) = 0`. The Boolean
is true only for the winner.

To apply a lock to the inventory from the start of this page, follow
[Reproduce a reservation race](how-to/check-reservations.md).

## Three and four workers

The number of delegates you pass to `Prove.Concurrent` sets the number of
workers. Each check covers exactly that many calls. A, B, C and D refer to the
delegates in argument order, and the results keep that order even when D
finishes first.

Some bugs need a third caller. Consider a connection pool with two slots. Its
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

<div class="fs-alt"></div>

```fsharp
open System.Threading

type Pool() =
    let mutable active = 0
    let gate = obj()
    member _.Active = active

    member _.TryConnect() =
        if active >= 2 then false
        else
            Interlocked.Increment(&active) |> ignore
            true
```

The spec `TwoConnections` starts with an empty pool and proves that two callers
cannot exceed the limit. Add a third caller, and two of them can compete for the
last slot:

```csharp
[ConcurrentProve]
static bool ThreeConnections()
{
    var pool = new Pool();
    var (a, b, c) = Prove.Concurrent(pool.TryConnect, pool.TryConnect, pool.TryConnect);
    return pool.Active <= 2;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt using the surrounding worker types and System delegates"
[<ConcurrentProve>]
let threeConnections () =
    let pool = Pool()
    let struct (_, _, _) =
        Prove.Concurrent(Func<bool>(pool.TryConnect), Func<bool>(pool.TryConnect),
                         Func<bool>(pool.TryConnect))
    pool.Active <= 2
```

This one fails:

1. A connects. `Active` is now 1.
2. B and C both read 1. Both see a free slot.
3. B raises the count to 2.
4. C raises it to 3. All three calls return true.

The atomic increment did its job, since no update was lost. The problem is that
C acted on a check that was out of date by the time it connected.

The fixed version holds one monitor across the check and the increment:

```csharp
public bool ConnectLocked()
{
    lock (gate) return TryConnect();
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt using the surrounding worker types and System delegates"
    member this.ConnectLocked() =
        lock gate (fun () -> this.TryConnect())
```

| Callers | Separate check and increment | Both operations under the same lock |
| --- | --- | --- |
| 3 | `ThreeConnections` finds an overbooking | `ThreeLocked` proves both properties |
| 4 | `FourConnections` finds an overbooking | `FourLocked` proves both properties |

The two properties are that the limit holds and that exactly two callers
succeed.

In F#, use `Action` for workers returning unit or `Func` for workers
returning values. The [F# examples](../tests/concurrency-fsharp/Races.fs)
include four atomic increments on the same counter.

```csharp
[ConcurrentProve]
static bool FourAtomic()
{
    var c = new SharedCounter();
    Prove.Concurrent(c.Increment, c.Increment, c.Increment, c.Increment);
    return c.Count == 4;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses worker types from tests/concurrency-fsharp/Races.fs"
[<ConcurrentProve>]
let fourAtomic () =
    let c = Counter()
    Prove.Concurrent(Action(c.Atomic), Action(c.Atomic), Action(c.Atomic), Action(c.Atomic))
    c.Value = 4
```

## Symbolic inputs

The examples so far start from fixed values. To cover every starting value, give
the spec parameters. They can be `int` or `bool`. The prover then treats them as
unknown values and looks for any combination that breaks the rule. This is what
"symbolic" means. You can use them to set the starting state and the arguments
passed to each worker.

Here two people withdraw from the same
[account](../tests/concurrency/Symbolic.cs). `Withdraw` checks the balance, then
subtracts the amount if it fits:

```csharp
public bool Withdraw(int amount)
{
    if (Balance < amount) return false;
    Balance -= amount;
    return true;
}

public bool WithdrawLocked(int amount)
{
    lock (gate) return Withdraw(amount);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/concurrency-fsharp/Races.fs"
member _.Withdraw(amount: int) =
    if current < amount then false
    else
        current <- current - amount
        true
member this.WithdrawLocked(amount: int) =
    lock gate (fun () -> this.Withdraw(amount))
```

The spec allows any nonnegative 32-bit balance and any two positive 32-bit
amounts. Put the `Prove.Assume` calls at the start of the spec.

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

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/concurrency-fsharp/Races.fs"
[<ConcurrentProve>]
let cannotOverdraw (balance: int) (amountA: int) (amountB: int) =
    Prove.Assume(balance >= 0)
    Prove.Assume(amountA > 0)
    Prove.Assume(amountB > 0)
    let account = Account(balance)
    let struct (a, b) = Prove.Concurrent(
        Func<bool>(fun () -> account.Withdraw(amountA)),
        Func<bool>(fun () -> account.Withdraw(amountB)))
    account.Balance >= 0 &&
        int64 account.Balance = int64 balance - (if a then int64 amountA else 0L) - (if b then int64 amountB else 0L)
```

The last condition says that the final balance is the starting balance minus
every withdrawal that reported success. It also catches a lost update, where
both withdrawals report success but the balance reflects only one. The
calculation uses 64-bit numbers so that two successful withdrawals from a small
balance can't make the expected value wrap around.

The check fails with `balance = 1, amountA = 1, amountB = 1`. Both callers see
enough money. A writes 0, then B reads 0 for its subtraction and writes −1. The
report gives the input values and the schedule together, so the values fit that
schedule.

`CannotOverdrawLocked` has the same inputs and the same rule, but calls
`WithdrawLocked`, which holds the account's lock during the whole call to
`Withdraw`. It passes with
`proved (all allowed inputs, all interleavings, 2 workers, sequential consistency)`.

Here is the locked version from the [C#](../tests/concurrency/Symbolic.cs)
and [F#](../tests/concurrency-fsharp/Races.fs) tests.

```csharp
[ConcurrentProve]
static bool CannotOverdrawLocked(int balance, int amountA, int amountB)
{
    Prove.Assume(balance >= 0);
    Prove.Assume(amountA > 0);
    Prove.Assume(amountB > 0);
    var account = new Account(balance);
    var (a, b) = Prove.Concurrent(
        () => account.WithdrawLocked(amountA),
        () => account.WithdrawLocked(amountB));
    return account.Balance >= 0
        && account.Balance == (long)balance - (a ? amountA : 0) - (b ? amountB : 0);
}
```

<div class="fs-alt"></div>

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

## Async workers

An `await` is a point where a method can pause. While it is paused, another
worker can change the data it was working with.

Use `Prove.ConcurrentAsync` to check two to four delegates that return tasks.
Keep the spec itself synchronous and Boolean: don't make it `async`. The marker
waits for all the workers and gives the spec their results in argument order.
Like `Prove.Concurrent`, it throws if you call it at runtime.

In the [C# example](../tests/concurrency/Async.cs), each worker saves the
counter in a local variable and then yields. `Task.Yield` pauses the method and
lets it continue later. The local keeps its value during the pause, even when
another worker changes the counter.

```csharp
public async Task Increment()
{
    int old = Count;
    await Task.Yield();
    Count = old + 1;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/concurrency-fsharp/Races.fs"
type AsyncCounter() =
    let mutable count = 0
    member _.Count = count
    member _.Increment() = task {
        let old = count
        do! Task.Yield()
        count <- old + 1
    }
    member _.Atomic() = task {
        do! Task.Yield()
        return Interlocked.Increment(&count)
    }
```

This spec starts two increments at zero and expects the count to reach two:

```csharp
[ConcurrentProve]
static bool AsyncLostUpdate()
{
    var c = new AsyncCounter();
    Prove.ConcurrentAsync(c.Increment, c.Increment);
    return c.Count == 2;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/concurrency-fsharp/Races.fs"
[<ConcurrentProve>]
let asyncLostUpdate () =
    let c = AsyncCounter()
    let struct (_, _) = Prove.ConcurrentAsync(Func<Task<unit>>(c.Increment), Func<Task<unit>>(c.Increment))
    c.Count = 2
```

It fails. In an async schedule, `resumes` marks the moment a paused worker
becomes active again.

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

Both workers saved 0 before either one wrote, so both write 1 and one increment
is lost. Look at the third line: A has resumed, but that does not give it
exclusive access to the counter. B can still read the old count before A writes.

The fix is to yield first and then do the whole update in one atomic step:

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

<div class="fs-alt"></div>

```fsharp no-check reason="Uses worker types from tests/concurrency-fsharp/Races.fs"
[<ConcurrentProve>]
let asyncAtomic () =
    let c = AsyncCounter()
    let struct (a, b) =
        Prove.ConcurrentAsync(Func<Task<int>>(c.Atomic), Func<Task<int>>(c.Atomic))
    c.Count = 2 && a <> b
```

This version is proved. It also checks that the two callers receive different
values.

### Async coverage

This section lists what the check supports. You can skip it until a check is
skipped or a schedule surprises you.

How async workers are scheduled:

- Each worker may start independently. Steps on shared fields can interleave
  before the first `await` and after the method resumes.
- A schedule often shows `A resumes` directly after `A awaits Task.Yield`. This
  does not mean the pause was short. Resuming restores only the worker's private
  state, so the checker can show it at once and still explore every ordering of
  the worker's next shared operation. The trace gives one such ordering and does
  not assign times to the events.

What you can use:

- Delegates returning `Task`, when you don't need a result. For a result tuple,
  use `Task<int>`, `Task<bool>` or F# `Task<unit>`.
- The same `int` and `bool` spec inputs as for synchronous workers.
- `await Task.Yield()`. The checker follows the state machine that the compiler
  generates for it.
- `Task.CompletedTask` and supported `Task.FromResult` calls. The checker treats
  them as already complete.
- In C#, awaiting a child task directly, when the checker recognizes the
  compiler's `await` pattern. The code that pauses and the code that calls
  `GetResult` must use the same awaiter that was tested for completion.
  `AsyncNestedResult` is an example.
- A lock around an update that comes after a yield.

What is outside the supported model:

- Holding a monitor while the method is paused
- Starting child tasks that overlap
- Testing a child's `IsCompleted` yourself and then awaiting a different task,
  as in `AsyncProbeThenYield`
- Timers and external I/O
- Cancellation
- Custom awaiters
- `async void`
- Arbitrary task schedulers

Unsupported code produces a skip, which leaves your question open. A proof makes
no promise about timing, about fairness (whether every worker gets its turn), or
about which synchronization context the code resumes on.

## Detecting deadlocks

A deadlock happens when workers wait for each other's locks and none of those
workers can continue. You don't need a rule for it. Every `[ConcurrentProve]` check looks for
one, and a deadlock fails the check. That is so even when other workers can still
run, or when the rule holds on every run that finishes.

These two methods take the same locks in opposite orders. The spec runs one
against the other:

```csharp
public void Both()
{
    lock (Left)
    lock (Right)
        Count++;
}
public void Reverse()
{
    lock (Right)
    lock (Left)
        Count++;
}
```

<div class="fs-alt"></div>

```fsharp
type SharedCounter() =
    let left, right = obj(), obj()
    let mutable count = 0
    member _.Count = count
    member _.Both() =
        lock left (fun () -> lock right (fun () -> count <- count + 1))
    member _.Reverse() =
        lock right (fun () -> lock left (fun () -> count <- count + 1))
```

```csharp
[ConcurrentProve]
static bool OppositeOrder()
{
    var c = new SharedCounter();
    Prove.Concurrent(c.Both, c.Reverse);
    return c.Count == 2;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt using the surrounding worker types and System delegates"
[<ConcurrentProve>]
let oppositeOrder () =
    let c = SharedCounter()
    Prove.Concurrent(Action(c.Both), Action(c.Reverse))
    c.Count = 2
```

The report names the two places that are waiting and the locks that were taken
to get there. In order of events:

```text
A enters lock #1 (Left)
B enters lock #2 (Right)
A waits for lock #2 (Right) held by B
B waits for lock #1 (Left) held by A
```

A needs `Right`, which B holds. B needs `Left`, which A holds. Neither can go on.

The spec `ConsistentOrder` runs `Both` against `Both`. Both workers take `Left`
first, so the second one waits before it holds anything. It proves the same
final count.

What counts as a lock and as waiting:

- The checker tracks which object is locked, not which field names it. Two
  fields can refer to the same monitor. If two workers lock two different objects
  to protect the same counter, an update can still be lost.
- A worker can acquire a monitor it already holds. The checker counts how many
  times.
- A `Monitor.TryEnter` that fails lets the worker continue. It never counts as
  waiting.

### When the lock order depends on an input

A deadlock can hide behind a rare argument. In
[`DeadlockIfReversed`](../tests/concurrency/Symbolic.cs), worker B reverses the
order only when `key == 42 && reverse`:

```csharp
static void TakeBoth(SharedCounter c, int key, bool reverse)
{
    if (key == 42 && reverse) c.Reverse();
    else c.Both();
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt using the surrounding worker types and System delegates"
let takeBoth (c: SharedCounter) key reverse =
    if key = 42 && reverse then c.Reverse()
    else c.Both()
```

```csharp
[ConcurrentProve]
static bool DeadlockIfReversed(int key, bool reverse)
{
    var c = new SharedCounter();
    Prove.Concurrent(c.Both, () => TakeBoth(c, key, reverse));
    return c.Count == 2;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt using the surrounding worker types and System delegates"
[<ConcurrentProve>]
let deadlockIfReversed (key: int) (reverse: bool) =
    let c = SharedCounter()
    Prove.Concurrent(Action(c.Both), Action(fun () -> takeBoth c key reverse))
    c.Count = 2
```

The report gives the deadlock along with `key = 42, reverse = true`.

You could rule those inputs out with `Prove.Assume`. That is valid only if the
callers really guarantee it. The spec `SharedOrder` fixes the code for all
inputs instead: both workers call `TakeBoth` with the same arguments, so both
choose the same order. For `key = 42, reverse = true`, both acquire `Right`
first.

### Cycles of three or four locks

The [four-worker tests](../tests/concurrency/Workers.cs) also cover longer
cycles. In `FourCycle`, each worker holds one monitor and waits for the next.

```csharp
public void Take(object left, object right)
{
    lock (left) lock (right) { }
}
```

<div class="fs-alt"></div>

```fsharp
type Gates() =
    member _.Take(left: obj, right: obj) =
        lock left (fun () -> lock right (fun () -> ()))
```

```csharp
[ConcurrentProve]
static bool FourCycle()
{
    var g = new Gates();
    Prove.Concurrent(() => g.Take(g.One, g.Two), () => g.Take(g.Two, g.Three),
        () => g.Take(g.Three, g.Four), () => g.Take(g.Four, g.One));
    return true;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt using the surrounding worker types and System delegates"
[<ConcurrentProve>]
let fourCycle () =
    let g = Gates()
    let one, two, three, four = obj(), obj(), obj(), obj()
    Prove.Concurrent(
        Action(fun () -> g.Take(one, two)), Action(fun () -> g.Take(two, three)),
        Action(fun () -> g.Take(three, four)), Action(fun () -> g.Take(four, one)))
    true
```

```text
A waits for lock #2 (Two) held by B
B waits for lock #3 (Three) held by C
C waits for lock #4 (Four) held by D
D waits for lock #1 (One) held by A
```

The spec returns `true` whatever happens, so only the deadlock can make it fail.

`FourOrdered` makes D take One before Four. All four workers now acquire
monitors in increasing order, and the check passes.

A deadlock doesn't have to involve everyone. In `PartialCycle`, the report names
only B and C, even though D can still increment its counter.

### Supported synchronization

This is a reference list. Skip it until you need it.

These methods of `Interlocked` accept signed 32-bit and 64-bit instance fields.
Each runs in one step. Its arguments are evaluated before that step.

| Methods | Return value |
| --- | --- |
| `Increment`, `Decrement`, `Add` | The new value |
| `Exchange`, `CompareExchange`, `And`, `Or` | The previous value |
| `Read` (64-bit only) | The value at that step |

`Interlocked.Exchange` and `CompareExchange` also accept `nint` fields
at the selected native width. `Volatile.Read` and `Volatile.Write` on
`int`, `long` and `nint` instance fields each take one step under sequential
consistency. They do not make a read followed by a write atomic.
In [SplitUpdate](../tests/concurrency/Native.cs) both workers can read zero
and then both write one. Run with `--widths 32,64` to check both layouts.

For a shared `long` field, use these atomic operations inside the workers.
Ordinary concurrent `long` field reads and writes are unsupported. You can
read the value directly after the workers join. Arithmetic wraps at the
field width. A separate `Read` and `Exchange` can lose an update if two
workers read the same starting value before either writes.

These locking operations are supported:

- C# `lock` on an object, and F# `lock`.
- `Monitor.Enter`, immediate `Monitor.TryEnter` (without a timeout),
  `Monitor.Exit` and `Monitor.IsEntered`.
- The `ref bool` overloads (the `lockTaken` flag), when the flag is a local
  variable with a known value.
- Normal exits from a `try` run the `finally` blocks that apply, including nested
  releases.

These mistakes fail the check:

- A worker returns without releasing all its monitors.
- A worker locks a null reference.
- `lockTaken` is already true at the start.
- A worker exits a monitor it doesn't own.

A deadlock is reported only if some schedule can really reach it. A cycle that no
schedule can reach does not make a proof fail.

These are outside the model: timed waits, `Monitor.Wait`, `Pulse`,
`System.Threading.Lock` scopes, exception handlers that catch errors, and other
synchronization APIs. The check makes no guarantee about fairness or starvation,
which is when a worker waits forever because others keep going first.

## Checking write order

A common pattern is to prepare some data and then set a flag that says it is
ready. The order of the two writes matters. In these
[publication examples](../tests/concurrency/Races.cs), one worker writes and the
other checks that once `Claimed` is true, it can read the updated stock. Both
use the same object. At first `Claimed` is false and `Stock` is 1.

```csharp
public bool Publish() { Stock = 2; Claimed = true; return true; }
public bool PublishTooEarly() { Claimed = true; Stock = 2; return true; }
public bool ReadPublication()
{
    bool ready = Claimed;
    int observed = Stock;
    return !ready || observed == 2;
}
```

<div class="fs-alt"></div>

```fsharp
type Inventory() =
    let mutable stock = 1
    let mutable claimed = false

    member _.Publish() =
        stock <- 2
        claimed <- true
        true

    member _.PublishTooEarly() =
        claimed <- true
        stock <- 2
        true

    member _.ReadPublication() =
        let ready = claimed
        let observed = stock
        not ready || observed = 2
```

| Writer order | Result under sequential consistency |
| --- | --- |
| `Stock = 2` then `Claimed = true` | `PublicationOrder` proves the reader sees 2 if it sees the flag. |
| `Claimed = true` then `Stock = 2` | `EarlyPublication` finds a reader that sees the flag followed by 1. |

The proof of `PublicationOrder` depends on
[sequential consistency](#how-the-check-works). It cannot justify publishing data
without synchronization on the CLR, the .NET runtime.

<a id="f-example"></a>

## F# setup and delegates

The F# version of the first race is [at the top of the page](#two-callers-one-item). A few
things differ from C#:

- Compile [Prove.fs](../annotations/Prove.fs) before the file with your specs.
- Wrap workers that return a value in `System.Func`, and workers that return unit
  in `System.Action`. For example, `Func<bool>(inventory.TryReserve)`.
- For task workers, use `System.Func` as well: `Func<Task<int>>(c.Atomic)`.
- The results come back as a struct tuple, so write `let struct (a, b) = ...`.

The [F# tests](../tests/concurrency-fsharp/Races.fs) cover races, atomic updates,
locks, deadlocks, symbolic inputs and `task { ... }` workers.

## Reducing the number of schedules

You can skip this section unless a check reports an exploration limit, or you
want to know how the checker covers so many orders.

Two workers with ten shared events each have 184,756 possible interleavings. The
checker avoids repeated work with two optimizations. They run automatically for
every supported number of workers, and neither changes what a proof claims under
sequential consistency.

### Independent events

Some events can swap places without changing anything. Two reads are one
example. Accesses to different fields or different objects are another,
including supported atomic updates and `Volatile` reads and writes of `int`
fields. The checker doesn't repeat such events in
every order. This is called **partial-order reduction**.

To decide whether two events are independent, the checker compares the actual
objects and the bytes that each event touches. It treats monitor operations
conservatively.

Two events can be independent now and still lead to a race later. In
[`LateConflict`](../tests/concurrency/Reduction.cs), A reads `X` while B
increments `Y` and then writes `X`. A's read can swap with both of B's accesses
to `Y`, but not with the write to `X`. The checker lets B move past the accesses
to `Y` while it holds A back. The record of workers held back is called a sleep
set. It still finds the schedule where B writes `X = 1` before A reads it.

### Repeated states

Two schedules can arrive at exactly the same state. The checker then explores the
rest only once. This is called **exact state merging**. "The same state" means
that all of these agree:

- The memory, with any unknown input values in it
- The conditions on the inputs that led there (the path condition)
- Each worker's stack and local variables, and its saved async fields
- Return values
- Who owns each lock, and which releases are pending
- The work that was deferred

The checker keeps one of the schedules to show in a report.

Equal memory alone isn't enough. In `FirstTicket`, two atomic increments always
leave 2 in the counter, but either worker can get ticket 1. Both outcomes
matter, so the checker keeps both.

### When the limit is reached

| [C# example](../tests/concurrency/Reduction.cs) | With reductions | Without reductions |
| --- | --- | --- |
| `IndependentFields` increments two different fields five times each | Proved | Exploration limit |
| `IndependentVolatile` reads and writes two different fields with `Volatile` | Proved | Exploration limit |
| `SharedAtomic` performs ten atomic increments per worker on one field | Proved | Exploration limit |
| `BeyondBudget` interleaves atomic increments and decrements | Exploration limit | Exploration limit |

`BeyondBudget` reaches the same number by different routes, and each route gives
a differently written formula for it. Exact merging can miss that such formulas
are equal. The check is then skipped, and your question stays open. Fewer
shared steps in each worker may bring it back under the limit.

To compare results without the two optimizations, set the environment variable
`DOTNETPROVE_CONCURRENT_REDUCTION=0`. This runs the original search with the same
limits. The [regression tests](../tests/concurrency-enumeration.py) also compare
the two modes against outcomes that were listed independently.

## What the proof covers

A passing check covers every allowed input and every supported interleaving, for
the exact number of workers and the setup in the spec. Within those, it shows
that:

- The rule holds after all workers finish.
- There is no deadlock.
- There is no supported runtime error, such as a division by zero.

It does **not** show that:

- The code is free of conflicting accesses. Two workers may still touch the same
  field without a lock, as long as your rule holds.
- The code is safe on weaker memory models than sequential consistency.
- The code is safe with more callers than you passed.

### Writing the spec

- The spec must be static, non-generic and return a Boolean.
- It can have zero or more parameters, of type `int` or `bool`.
- Create the objects before the call to `Prove.Concurrent` or
  `Prove.ConcurrentAsync`. Make exactly one such call, directly in the spec.
- Pass two to four delegates without parameters. Synchronous workers must either
  all return `void`, or each return `bool`, `int` or `long`. For workers that return
  tasks, see [async coverage](#async-coverage).
- Put other checks, such as `[Prove]` or `[NoAlloc]`, on a separate method.
- Put `Prove.Assume` calls at the start. They define which inputs are allowed. If
  they contradict each other, so that no input is allowed, the check reports an
  error.
- `Prove.Assume` inside a worker or after the call is unsupported, because it
  could hide a failing schedule.

### Execution model

- The model assumes [sequential consistency](#how-the-check-works).
- Each compiled read or write of an instance `int` or `bool` field is one atomic
  event.
- Each worker's events stay in program order. A read sees the most recent write
  to that field by any worker.
- Each worker has its own stack and local variables. Local arithmetic,
  comparisons, branches and supported helper calls use those, so they
  don't mix with another worker's values.

### Limits on worker code

A synchronous worker or helper without exception handlers may take up to 32
backward branches per invocation. The check must finish every feasible path
within this limit. A path that still needs another iteration causes a skip.

These are outside the model:

- Shared static fields
- Writes to captured local variables
- Recursion and loops in the spec, task workers or methods with exception handlers
- Contract summaries, meaning the use of a method's contract in place of its body

A field that holds a lock object must refer to the same object during the whole
run.

Each check may use up to 20,000 scheduler steps and 512 completed paths. Both are
counted after the reductions above, and include the branches that depend on
inputs. Going over either limit skips the check.

A skipped check prints `FAIL`, the word `skipped` and the reason. This one comes
from a worker with a `while` loop:

```text
FAIL RepeatedState (nint 64): skipped: [ConcurrentProve] exceeded 32 backward branches in Inventory::Spin
```

A skip, a timeout or an unknown answer means that you don't know whether the code
is safe. When a check fails, the report shows one schedule for each distinct
failure.
