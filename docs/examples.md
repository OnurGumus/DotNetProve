# Worked examples

[Order histories](#order-histories) · [F# bank](#f-bank) · [C# quicksort](#c-quicksort)

Run these examples from the repository root with [the CLI installed](cli.md#install-as-a-net-tool)
or [run the prover from source](cli.md#run-from-source). The [test suite](https://github.com/OnurGumus/DotNetProve/blob/main/tests/run.sh)
checks them too.

## Order histories

To write both a transition check and a history check from scratch,
[trace an order retry](how-to/check-order-history.md).

An order starts in `Pending`. Can a customer ship it without ever sending
`Pay`? The [C#](../tests/histories/Orders.cs) and [F#](../tests/histories-fsharp/Orders.fs)
specs check the actual transition function over all finite command histories.
Run any version from the repository root.

```sh
dotnet build tests/histories -c Release
dotnet prove tests/histories/bin/Release/net10.0/Specs.dll --only ShipmentRequiresPayment
```

```sh
dotnet build tests/histories-fsharp -c Release
dotnet prove tests/histories-fsharp/bin/Release/net10.0/Specs.dll --only shipmentRequiresPayment
```

The [F# discriminated union version](../tests/histories-unions/Orders.fs)
uses named cases for both status and command. You can also discover rules
from the unannotated transition.

```sh
dotnet build tests/histories-unions -c Release
dotnet prove tests/histories-unions/bin/Release/net10.0/Specs.dll --only shipmentRequiresPayment
dotnet prove tests/histories-unions/bin/Release/net10.0/Specs.dll --only apply --suggest --suggest-initial Pending --suggest-specs
```

All three payment checks should report `proved (all finite histories)`. To reproduce
a failure, replace the name after `--only` with `UnpaidShipment` in C# or
`unpaidShipment` in F#. A faulty retry restores a cancelled order to `Paid`.
The checker finds a history that exploits this mistake.

```text
history = [Cancel, Retry, Ship], state = Shipped, Pay seen = false
```

The failure examples intentionally exit with code 1. The [state machine
guide](proofs.md#order-state-machines) explains the rules, the history flag
and the exploration limit.

## F# bank

To isolate how fees affect the remaining allowance, start with
[a single withdrawal](how-to/check-withdrawals.md).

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

To see how a sorted result can lose a value, [check a two-element swap](how-to/preserve-duplicates.md).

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
