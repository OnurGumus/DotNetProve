# Reproduce a reservation race

One item remains. Two customers try to reserve it at the same moment, and both
get a confirmation. This is a race: a bug that depends on how the steps of two
calls happen to mix. It is hard to catch with a test, because it shows up only
when the timing is wrong.

The rule is that exactly one customer should receive a confirmation and the stock
should end at zero. Checking only the final count could miss two customers holding
confirmations for the same item.

## Give both callers the same inventory

Use a [proof project](index.md#set-up-a-proof-project) with the
experimental `ConcurrentProve` marker. Replace `Class1.cs` or `Library.fs` with this file.
The method `TryReserve` has the race. The `gate` field is unused for now.

```csharp
sealed class Inventory
{
    public int Stock = 1;
    readonly object gate = new();

    public bool TryReserve()
    {
        if (Stock <= 0) return false;
        Stock--;
        return true;
    }
}

static class Reservations
{
    [ConcurrentProve]
    static bool OneConfirmation()
    {
        var inventory = new Inventory();
        var (a, b) = Prove.Concurrent(inventory.TryReserve, inventory.TryReserve);
        return a != b && inventory.Stock == 0;
    }
}
```

<div class="fs-alt"></div>

```fsharp
module Reservations

open System

type Inventory() =
    let mutable stock = 1
    let gate = obj()
    member _.Stock = stock

    member _.TryReserve() =
        if stock <= 0 then false
        else
            stock <- stock - 1
            true

[<ConcurrentProve>]
let OneConfirmation () =
    let inventory = Inventory()
    let struct (a, b) =
        Prove.Concurrent(Func<bool>(inventory.TryReserve), Func<bool>(inventory.TryReserve))
    a <> b && inventory.Stock = 0
```

`[ConcurrentProve]` asks the prover to try every order in which the two calls can
overlap. `Prove.Concurrent` takes the two calls as delegates, and the results on
this page refer to them as **workers** A and B.

- Create the object once, before the workers start, so that both share it.
- The tuple positions identify the first and second delegates, regardless of which
  finishes first.
- For two Booleans, `a != b` in C# or `a <> b` in F# requires exactly one success. A method that refuses
  everyone would also fail this check.

## Trace the conflicting operations

```sh
dotnet build -c Release
dotnet prove bin/Release/net10.0/Specs.dll --only OneConfirmation --report json
```

Look for `"status":"refuted"` and `"workers":2` in the check's `concurrency` field.
Leave off `--report json` for a shorter report on one line. It starts with
`FAIL OneConfirmation` and contains the failing schedule, the exact order of the
steps:

```text
A reads Stock = 1, A reads Stock = 1, B reads Stock = 1, A writes Stock = 0, A returns true, B reads Stock = 0, B writes Stock = -1, B returns true
```

In the JSON, read `problems[].schedule.steps` in order. Each worker reads `Stock`
twice. The first read checks availability. The second is part of the decrement,
which reads the value and then writes one less. Keep the two apart as you read. One
possible interleaving, meaning one way the steps can mix, looks like this.

| Worker A | Worker B | Stock |
| --- | --- | ---: |
| Checks 1 is available | | 1 |
| | Checks 1 is available | 1 |
| Reads 1 for decrement | | 1 |
| | Reads 1 for decrement | 1 |
| Writes 0 and returns true | | 0 |
| | Writes 0 and returns true | 0 |

Here the final stock is 0, which looks correct, and `a != b` is what catches the
mistake. Your schedule may end at −1, like the one above, if the second decrement
reads zero.

In both cases the second caller passed the test before the first
reservation became visible. An atomic decrement, one that happens as a single step
such as `Interlocked.Decrement`, still allows both callers to pass that test.

## Protect the decision and the update

The check and the decrement must happen together, with no other caller in between.
Replace the body inside `TryReserve`. Use the same lock for both calls.

```diff
-        if (Stock <= 0) return false;
-        Stock--;
-        return true;
+        lock (gate)
+        {
+            if (Stock <= 0) return false;
+            Stock--;
+            return true;
+        }
```

<div class="fs-alt"></div>

```diff
-        if stock <= 0 then false
-        else
-            stock <- stock - 1
-            true
+        lock gate (fun () ->
+            if stock <= 0 then false
+            else
+                stock <- stock - 1
+                true)
```

Rebuild and rerun the same command. Expect `proved` with two workers and
sequential consistency. Without `--report json`, the line is:

```text
ok   OneConfirmation (nint 64): proved (all interleavings, 2 workers, sequential consistency)
```

The second caller now has to wait for the lock. When it gets in, it reads zero and
returns `false`. **Sequential consistency** is the model of memory the check uses:
reads and writes happen one at a time, in a single order that every worker sees.
Real threads can see each other's writes later than that when there is no lock.
[How the check works](../concurrency.md#how-the-check-works) explains the
difference.

Keep the same initial stock and both parts of the assertion when checking
your own fix.

## Match the production boundary

The proof covers two calls sharing this instance. Check whether that matches your
system:

- **Several instances.** A lock on one instance cannot protect a second instance
  writing to the same remote store.
- **More callers.** For two available places, try
  [three workers](../concurrency.md#three-and-four-workers) and count the successful
  results.
- **Async methods.** For a method that suspends, use
  [async workers](../concurrency.md#async-workers) and follow reads across
  each await and resumption.

Two limits apply to the result. Automatic replay, which runs a counterexample in
.NET, skips concurrent schedules. An unsupported operation or
[exploration limit](../concurrency.md#what-the-proof-covers) leaves the race
unresolved.
