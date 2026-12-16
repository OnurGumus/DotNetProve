# Check an implementation against its interface

A stock feed reports the number of units on hand. Zero is a valid report.
If a warehouse rejects zero, a customer can still order the last item
after it has sold out. Check that a replacement warehouse accepts every
valid report, returns the reported count and keeps its stock nonnegative.

## Put the promise on the interface

Create a [C# proof project](index.md#set-up-a-proof-project) named `Specs`
beside your DotNetProve checkout. Keep `CONTRACTS_FULL` enabled. Replace
`Specs/Class1.cs` with this code.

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

`StockFeedContract` gives the interface a place to put executable contract
expressions. Only its contract block matters. The prover checks the body
of `Warehouse.SetCount`, so changing the placeholder `return default`
cannot fix a faulty warehouse.

## Find the rejected input

Run these commands in `Specs` with Z3 on your path.

```sh
dotnet build -c Release
dotnet run -c Release --project ../DotNetProve/src/DotNetProve -- bin/Release/net10.0/Specs.dll --only SetCount
```

Look for `requires more than IStockFeed::SetCount` and `count = 0`.
Checking the method against its own precondition alone would exclude
that input. A caller using the interface has every reason to pass zero.

## Repair the implementation

Change the precondition inside `Warehouse` and rerun both commands.

```diff
-        Contract.Requires(count > 0);
+        Contract.Requires(count >= 0);
```

The method now proves. The interface admits zero, the result equals the
input on every return, and the inherited invariant holds at method exit.
The result check alone would allow a method to return the right number
while writing a negative count to storage.

Try two independent mistakes in the fixed version.

| Change in `Warehouse` | Expected failure |
| --- | --- |
| Return `0` for every report | `breaks the Ensures of IStockFeed::SetCount` for a positive count |
| Store `units = -1;` and return `count` | `breaks the invariant of Warehouse` even though the result is correct |

Restore the fix and run the whole assembly without `--only` to check
construction and the other methods, too. To guarantee that the stored
count always equals the report, add a separate check that reads the
stock after the update. A nonnegative value alone leaves that question open.

## Apply this to your project

Keep implementations in the assembly being checked. A successful run
covers the methods it lists. An implementation loaded later needs its
own check. See [interface contracts](../specs.md#interface-contracts)
for F# syntax and [inherited invariants](../specs.md#inherited-invariants)
for the checks on base methods.
