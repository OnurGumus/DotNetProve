# Reproduce a reservation race

One item remains. Two customers try to reserve it. Exactly one should
receive a confirmation and the stock should end at zero. Checking only
the final count could miss two customers holding confirmations for
the same item.

## Give both callers the same inventory

Use a [C# proof project](index.md#set-up-a-proof-project) with the
experimental `ConcurrentProve` marker. Replace `Class1.cs` with this file.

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

Create the object once, before the workers start. The tuple positions
identify the first and second delegates, regardless of which finishes
first. For two Booleans, `a != b` requires exactly one success. A method
that refuses everyone would also fail this check.

## Trace the conflicting operations

```sh
dotnet build -c Release
dotnet prove bin/Release/net10.0/Specs.dll --only OneConfirmation --report json
```

Look for `refuted` and two workers in the check's `concurrency` field.
Read `problems[].schedule.steps` in order. Separate the availability
read from the second read inside `Stock--`. One possible interleaving
looks like this.

| Worker A | Worker B | Stock |
| --- | --- | ---: |
| Checks 1 is available | | 1 |
| | Checks 1 is available | 1 |
| Reads 1 for decrement | | 1 |
| | Reads 1 for decrement | 1 |
| Writes 0 and returns true | | 0 |
| | Writes 0 and returns true | 0 |

Your schedule may end at −1 if the second decrement reads zero.
In both cases the second caller passed the test before the first
reservation became visible. An atomic decrement alone still allows
both callers to pass that test.

## Protect the decision and the update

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

Rebuild and rerun the same command. Expect `proved` with two workers and
sequential consistency. The second caller now reads zero inside the lock.
Keep the same initial stock and both parts of the assertion when checking
your own fix.

## Match the production boundary

The proof covers two calls sharing this instance. A lock on one instance
cannot protect a second instance writing to the same remote store.
For two available places, try [three workers](../concurrency.md#three-and-four-workers)
and count the successful results. For a method that suspends, use
[async workers](../concurrency.md#async-workers) and follow reads across
each await and resumption. Automatic replay skips concurrent schedules.
An unsupported operation or [exploration limit](../concurrency.md#what-the-proof-covers)
leaves the race unresolved.
