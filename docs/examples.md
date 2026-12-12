# Worked examples

Both projects are checked by [the test suite](../tests/run.sh). Run the commands from the
repository root with [the CLI installed](cli.md#install-as-a-net-tool).

## F# bank

```sh
dotnet build examples/bank -c Release
dotnet prove examples/bank/bin/Release/net10.0/Bank.dll
```

The [bank](../examples/bank/Bank.fs) models accounts with a balance cap, a daily withdrawal limit
and a freeze. A transfer pays a fee to a third account. Here is part of the report.

```text
ok   transfer (nint 64): proved (with the contracts of Bank/Account::Deposit, Bank/Account::Withdraw)
ok   otherAccountsUntouched (nint 64): proved (with the contracts of Bank::transfer)
ok   frozenStays (nint 64): proved (with the contracts of Bank::transfer, Bank/Account::Freeze)
ok   enoughMeansDone (nint 64): fails, as it must: returns false at Bank::enoughMeansDone when x = 8388610 (0x800002), a = { balance = 8388610, ... }, ...
```

The contract for `transfer` says where every cent goes. The spec `enoughMeansDone` claims
that if account `a` can afford `x`, the transfer goes through. In the counterexample,
the balance exactly matches `x`, leaving nothing for the fee. The check reports `ok`
because [`[<ProveFails>]`](specs.md) tells the prover to expect a counterexample.

## C# quicksort

[QuickSort.cs](../examples/quicksort/QuickSort.cs) sorts a non-null `byte[]` of any length in place.
Its public method checks two properties.

```csharp
Prove.EnsuresPermutation(a);
Contract.Ensures(Contract.ForAll(0, a.Length, i => i == 0 || a[i - 1] <= a[i]));
```

The first says that each byte occurs exactly as often as it did on entry. The second says the
result is in ascending order. Changing `[1, 1, 2]` into `[1, 2, 2]` would satisfy the second
and fail the first, as [LostDuplicate](../tests/csharp/ForAll.cs) demonstrates.

`Partition` places the original pivot between the two ranges. Each recursive sort carries
lower and upper bounds so it can prove that its elements stay on the correct side of the pivot.
Both methods declare `Prove.Modifies(a, lo, hi)`. This lets each recursive call rely on the
pivot and the other partition staying untouched when they lie outside the call's range.
Each recursive call decreases the range length. This proves termination in the model. Deep
recursion can still exhaust the runtime stack, especially with an already sorted array and a
first-element pivot.

```sh
dotnet build examples/quicksort -c Release
dotnet prove examples/quicksort/bin/Release/net10.0/QuickSort.dll
```
