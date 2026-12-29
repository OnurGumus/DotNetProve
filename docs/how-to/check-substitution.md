# Check an implementation against its interface

A stock feed reports the number of units on hand. Zero is a valid report.
If a warehouse rejects zero, a customer can still order the last item
after it has sold out.

Code that calls an interface sees only the interface's promises. An
implementation that asks for more than the interface does will surprise its
callers. In this guide you check that a replacement warehouse accepts every
valid report, returns the reported count and keeps its stock nonnegative.

## Put the promise on the interface

Create a [proof project](index.md#set-up-a-proof-project) named `Specs`
beside your DotNetProve checkout. Keep `CONTRACTS_FULL` enabled. Replace
`Class1.cs` or `Library.fs` with this code.

```csharp
using System.Diagnostics.Contracts;

[ContractClass(typeof(StockFeedContract))]
public interface IStockFeed
{
    int SetCount(int count);
}

[ContractClassFor(typeof(IStockFeed))]
abstract class StockFeedContract : IStockFeed
{
    public int SetCount(int count)
    {
        Contract.Requires(count >= 0);
        Contract.Ensures(Contract.Result<int>() == count);
        return default;
    }
}

public abstract class Inventory
{
    protected int units;

    [ContractInvariantMethod]
    private void Valid() => Contract.Invariant(units >= 0);
}

public sealed class Warehouse : Inventory, IStockFeed
{
    public int SetCount(int count)
    {
        Contract.Requires(count > 0);
        units = count;
        return units;
    }
}
```

<div class="fs-alt"></div>

```fsharp
module Stock

open System.Diagnostics.Contracts

[<ContractClass(typeof<StockFeedContract>)>]
type IStockFeed =
    abstract SetCount: int -> int

and [<AbstractClass; ContractClassFor(typeof<IStockFeed>)>] StockFeedContract() =
    interface IStockFeed with
        member _.SetCount count =
            Contract.Requires(count >= 0)
            Contract.Ensures(Contract.Result<int>() = count)
            0

[<AbstractClass>]
type Inventory() =
    [<DefaultValue>]
    val mutable internal units: int

    [<ContractInvariantMethod>]
    member private this.Valid() = Contract.Invariant(this.units >= 0)

type Warehouse() =
    inherit Inventory()
    interface IStockFeed with
        member this.SetCount count =
            Contract.Requires(count > 0)
            this.units <- count
            this.units
```

There are four types:

| Type | Role |
| --- | --- |
| `IStockFeed` | The interface that callers use. `[ContractClass]` names the class that holds its contract. |
| `StockFeedContract` | The contract. It accepts any count of zero or more and promises to return that count. |
| `Inventory` | A base class that stores the units. `Contract.Invariant` states a condition that every object must satisfy between calls: `units` is never negative. |
| `Warehouse` | The implementation to check. |

An interface method has no body to write a contract in. `StockFeedContract` gives
the interface a place to put executable contract expressions. Only its contract
block matters. The prover checks the body of `Warehouse.SetCount`, so changing the
placeholder result (`default` in C#, `0` in F#) cannot fix a faulty warehouse.

There is no `[Prove]` method here. The contract on the interface is the claim.

## Find the rejected input

Run these commands in `Specs` with Z3, the solver DotNetProve uses, on your path.
[Run from source](../cli.md#run-from-source) explains the setup. If you installed
the tool, write `dotnet prove` in place of `dotnet run` through the last `--`.

```sh
dotnet build -c Release
dotnet run -c Release --project ../DotNetProve/src/DotNetProve -- bin/Release/net10.0/Specs.dll --only SetCount
```

Look for `requires more than` and `count = 0`. F# qualifies the method as
`Stock.IStockFeed.SetCount`. Here is the C# output.

```text
FAIL SetCount (nint 64): requires more than IStockFeed::SetCount at Warehouse::SetCount IL_0004 when count = 0 (0x0), this = { units = 0 }
```

The interface allows a count of zero, and the warehouse demands more than zero.
Checking the method against its own precondition alone would exclude
that input. A caller using the interface has every reason to pass zero.

## Repair the implementation

Change the precondition inside `Warehouse` and rerun both commands.

```diff
-        Contract.Requires(count > 0);
+        Contract.Requires(count >= 0);
```

<div class="fs-alt"></div>

```diff
-            Contract.Requires(count > 0)
+            Contract.Requires(count >= 0)
```

The method now proves, for three reasons:

- The warehouse accepts zero, as the interface does.
- The result equals the input on every return.
- The inherited invariant, `units >= 0`, holds when the method exits.

The result check alone would allow a method to return the right number
while writing a negative count to storage.

### Try two more mistakes

Try two independent mistakes in the fixed version. Each breaks a different
promise.

| Change in `Warehouse` | Expected failure |
| --- | --- |
| Return `0` for every report | `breaks the Ensures of IStockFeed::SetCount` for a positive count |
| Store `units = -1;` and return `count` | `breaks the invariant of Warehouse` even though the result is correct |

Restore the fix and run the whole assembly without `--only` to check
construction and the other methods, too. The constructor appears as `.ctor`.

To guarantee that the stored count always equals the report, add a separate check
that reads the stock after the update. A nonnegative value alone leaves that
question open.

## Apply this to your project

Keep implementations in the assembly being checked. A successful run
covers the methods it lists. An implementation loaded later needs its
own check. See [interface contracts](../topics/type-contracts.md#interface-contracts)
for F# syntax and [inherited invariants](../topics/type-contracts.md#inherited-invariants)
for the checks on base methods.
