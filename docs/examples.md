# Worked examples

[Benefit eligibility](#benefit-eligibility) · [Order histories](#order-histories) · [F# bank](#f-bank) · [C# quicksort](#c-quicksort) · [C# algorithms](#c-algorithms)

Run these examples from the repository root with [the CLI installed](cli.md#install-as-a-net-tool)
or [run the prover from source](cli.md#run-from-source). The [test suite](https://github.com/OnurGumus/DotNetProve/blob/main/tests/run.sh)
checks the bank and quicksort reports. The algorithm projects have their own runner.

## Benefit eligibility

Ada earns 7,000 in salary and 3,000 from freelance work. She qualifies
for a benefit with a limit of 10,000. What could still go wrong between
reading her payments and sending the approved IDs to payroll?

Each guide starts with a complete file and a small bug. Predict which
checks will pass, run the prover, then change one line and try again.

| Step | Question | Technique |
| --- | --- | --- |
| 1. [Filter income records](how-to/check-income.md) | Why does a strict cutoff pass two checks? | F# decimal unions, `List.sumBy`, `IsFilterOf` and `IsSubsequenceOf` |
| 2. [Apply a salary increase](how-to/check-raise.md) | Did every salary actually go up by 100? | Nested `List.map` and pairwise checks with `List.forall2` |
| 3. [Approve unique IDs](how-to/check-beneficiaries.md) | Can a new hold add a beneficiary? | F# set intersection, difference, union and subset |
| 4. [Keep the application register](how-to/check-hashset.md) | Did payroll accidentally change the audit team's copy? | C# `HashSet<T>`, aliases and `SetEquals` |

**Choose what must survive the operation.** Each payment counts, even
when two payments have the same amount. A list preserves both. Once the
question becomes “who receives a benefit?”, an ID should appear only
once. The last two guides start with sets of IDs. They cover the same
policy in two languages. They assume the IDs have already been assigned.

### Try the checks in this checkout

From the repository root, build the prover and the example assemblies.
Use [Z3 on your path](cli.md#run-from-source) or set the `Z3` environment
variable. The examples below use the matching annotations from this tree.
Use replay only on code you trust.

```sh
dotnet build src/DotNetProve -c Release
dotnet build tests/fsharp -c Release
dotnet build tests/csharp -c Release
dotnet src/DotNetProve/bin/Release/net10.0/DotNetProve.dll tests/fsharp/bin/Release/net10.0/Specs.dll --only correctFilter
dotnet src/DotNetProve/bin/Release/net10.0/DotNetProve.dll tests/fsharp/bin/Release/net10.0/Specs.dll --only dropsBoundary --replay
dotnet src/DotNetProve/bin/Release/net10.0/DotNetProve.dll tests/csharp/bin/Release/net10.0/Specs.dll --only WrongAlias
```

- `correctFilter` should prove that the filter keeps exactly the people who qualify.
- `dropsBoundary` rejects someone earning exactly 10,000. Look for
  `expected included, actual excluded`.
- `WrongAlias` fails when both arguments refer to the same set. Look for
  `when b is a`. A symbolic set count alone cannot be replayed.

`dropsBoundary` and `WrongAlias` use `ProveFails`, so their commands exit
successfully when DotNetProve finds the expected failures.

Replace the name after `--only` to explore these variations in the
corresponding assembly.

| Source | Spec | What to look for |
| --- | --- | --- |
| [F# incomes](../tests/fsharp/IncomeLists.fs) | `boundedTotal` | A per-payment bound scales with length, even beyond eight payments. |
| [F# incomes](../tests/fsharp/IncomeLists.fs) | `sameOrderedTotal` | The zero-seeded `List.fold` and `List.sumBy` add the same amounts in order. |
| [F# incomes](../tests/fsharp/IncomeLists.fs) | `unrestrictedFilter` | A decimal sum can overflow before the filter decides who qualifies. |
| [F# incomes](../tests/fsharp/IncomeLists.fs) | `losesOldBoundary` | A strict comparison loses an earlier match at an unchanged cutoff. |
| [F# incomes](../tests/fsharp/IncomeLists.fs) | `salaryCapTwice` | Capping every salary a second time leaves each amount unchanged. |
| [F# sets](../tests/fsharp/Collections.fs) | `equalCountsAreInsufficient` | Two singletons can hold different IDs. |
| [C# sets](../tests/csharp/HashSetChecks.cs) | `ToggleTwice` | Toggling the same IDs twice restores the original membership when the inputs are separate. |
| [C# sets](../tests/csharp/HashSetChecks.cs) | `SameCountStillWrites` | Replacing one ID by another changes a protected set without changing its count. |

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

## C# algorithms

The [algorithm examples](../examples/algorithms/README.md) keep the implementation,
proof and runtime checks in separate files. Start with a dictionary search and a
linked list reversal. Run the following from the repository root with Python 3.9+,
the .NET 10 SDK or newer and Z3 on PATH or in `Z3`.

```sh
python3 examples/algorithms/check.py TwoSum ReverseList
```

Omit the project names to run all 18 examples. The runner builds the local
prover, runs each implementation against its runtime checks and verifies the
named specs at both native integer widths. A missing or skipped spec fails
the run.

| Project | What the spec asks |
| --- | --- |
| [TwoSum](../examples/algorithms/TwoSum/Proof.cs) | Do two distinct indices [identify a valid pair](proofs.md#dictionary-lookups-in-a-loop) whenever one exists? |
| [MergeSortedArray](../examples/algorithms/MergeSortedArray/Proof.cs) | Does the merge preserve [order and multiplicity](proofs.md#merging-and-compacting-sorted-arrays)? |
| [NumberOfIslands](../examples/algorithms/NumberOfIslands/Proof.cs) | Does the traversal [count each component](proofs.md#counting-connected-components) exactly once? |
| [Trie](../examples/algorithms/Trie/Proof.cs) | Do [exact and prefix searches](proofs.md#prefix-sets) agree with every prior insertion? |
| [ReverseList](../examples/algorithms/ReverseList/Proof.cs) | Does the result visit every [original node](proofs.md#linked-node-identity-and-order) in reverse order? |
| [SortLinks](../examples/algorithms/SortLinks/Proof.cs) | Does a [recursive merge sort](proofs.md#sorting-a-linked-list) return the same nodes in key order? |

The [validation experiment](../examples/algorithms/Validation/README.md)
also runs faulty versions against unchanged specs. It records unsupported
cases and timeouts separately.
