# Worked examples

This page is a guided list of complete programs in the repository. Each section
says what question the example answers, how to run it, and what to look for in
the result.

| Example | Question it answers | Language |
| --- | --- | --- |
| [Benefit eligibility](#benefit-eligibility) | Does a filter keep exactly the right people? | F#, C# |
| [Order histories](#order-histories) | Can any sequence of commands ship an unpaid order? | C#, F# |
| [Expense approval](#expense-approval) | Can anyone approve their own expense? | C# |
| [F# bank](#f-bank) | Does a transfer account for every cent? | F# |
| [C# quicksort](#c-quicksort) | Is the result sorted, with no value lost? | C# |
| [C# algorithms](#c-algorithms) | Are 42 standalone algorithms correct? | C# |

New to DotNetProve? Do the [tutorial](tutorial/index.md) first, then start with
benefit eligibility.

Run these examples from the repository root, so you need a clone of the
repository. Use [the installed CLI](cli.md#install-as-a-net-tool)
or [run the prover from source](cli.md#run-from-source). The [test suite](https://github.com/OnurGumus/DotNetProve/blob/main/tests/run.sh)
checks the expense, bank and quicksort reports. The algorithm projects have their own runner.

## Benefit eligibility

Ada earns 7,000 in salary and 3,000 from freelance work. She qualifies
for a benefit with a limit of 10,000. What could still go wrong between
reading her payments and sending the approved IDs to payroll?

Four guides answer that, one step at a time. Each starts with a complete file
and a small bug. Predict which checks will pass, run the prover, then change one
line and try again.

| Step | Question | Technique |
| --- | --- | --- |
| 1. [Filter income records](how-to/check-income.md) | Why does a strict cutoff pass two checks? | F# decimal unions, `List.sumBy`, `IsFilterOf` and `IsSubsequenceOf` |
| 2. [Apply a salary increase](how-to/check-raise.md) | Did every salary actually go up by 100? | Nested `List.map` and pairwise checks with `List.forall2` |
| 3. [Approve unique IDs](how-to/check-beneficiaries.md) | Can a new hold add a beneficiary? | F# set intersection, difference, union and subset |
| 4. [Keep the application register](how-to/check-hashset.md) | Did payroll accidentally change the audit team's copy? | C# `HashSet<T>`, aliases (two variables for one object) and `SetEquals` |

**Choose what must survive the operation.** Each payment counts, even
when two payments have the same amount. A list preserves both. Once the
question becomes “who receives a benefit?”, an ID should appear only
once. The last two guides start with sets of IDs. They cover the same
policy in two languages. They assume the IDs have already been assigned.

### Try the checks in this checkout

The repository already contains finished versions of these checks. Two of them
look at the same rule: people whose incomes total at most 10,000 qualify. This
excerpt is from [IncomeLists.fs](../tests/fsharp/IncomeLists.fs):

```fsharp no-check reason="Excerpt from tests/fsharp/IncomeLists.fs"
[<Prove>]
let correctFilter (people: Person list) =
    Prove.Assume(List.forall valid people)
    Prove.IsFilterOf(people, eligible people, fun p -> total p <= 10_000m)
```

```fsharp no-check reason="Excerpt from tests/fsharp/IncomeLists.fs"
[<ProveFails("returns false")>]
let dropsBoundary (people: Person list) =
    Prove.Assume(List.forall valid people)
    let selected = List.filter (fun p -> total p < 10_000m) people
    Prove.IsFilterOf(people, selected, fun p -> total p <= 10_000m)
```

`Prove.IsFilterOf` asks whether a list holds exactly the people who match the
condition. `dropsBoundary` selects with `<` where the policy says `<=`.

From the repository root, build the prover and the example assemblies.
Use [Z3 on your path](cli.md#run-from-source) or set the `Z3` environment
variable. These commands run the prover from this checkout, so it matches the
annotations in the examples.

The second command uses `--replay`, which runs the failing input in .NET. Use
replay only on code you trust.

```sh
dotnet build src/DotNetProve -c Release
dotnet build tests/fsharp -c Release
dotnet build tests/csharp -c Release
dotnet src/DotNetProve/bin/Release/net10.0/DotNetProve.dll tests/fsharp/bin/Release/net10.0/Specs.dll --only correctFilter
dotnet src/DotNetProve/bin/Release/net10.0/DotNetProve.dll tests/fsharp/bin/Release/net10.0/Specs.dll --only dropsBoundary --replay
dotnet src/DotNetProve/bin/Release/net10.0/DotNetProve.dll tests/csharp/bin/Release/net10.0/Specs.dll --only WrongAlias
```

1. `correctFilter` should prove that the filter keeps exactly the people who qualify.
2. `dropsBoundary` rejects someone earning exactly 10,000. Look for
   `expected included, actual excluded`. The input in the message is one person
   with a single payment of 10,000: `Incomes = [Freelancer 10000m]`.
3. `WrongAlias` adds an ID to set `b` and claims that set `a` doesn't change. It
   fails when both arguments refer to the same set. Look for `when b is a`.
   This one can't be replayed, because the report gives only a symbolic count
   for the set, `a.Count = 0`, and a count alone is not enough to rebuild the input.

`dropsBoundary` and `WrongAlias` use `ProveFails`, which says that a failure is
the expected result. Their lines start with `ok` and say `fails, as it must`,
and their commands exit successfully.

#### More checks to run

Replace the name after `--only` to explore these variations in the
corresponding assembly.

| Source | Spec | What to look for |
| --- | --- | --- |
| [F# incomes](../tests/fsharp/IncomeLists.fs) | `boundedTotal` | A per-payment bound scales with length, even beyond eight payments. |
| [F# incomes](../tests/fsharp/IncomeLists.fs) | `sameOrderedTotal` | The zero-seeded `List.fold` and `List.sumBy` add the same amounts in order. |
| [F# incomes](../tests/fsharp/IncomeLists.fs) | `unrestrictedFilter` | A decimal sum can overflow before the filter decides who qualifies. |
| [F# incomes](../tests/fsharp/IncomeLists.fs) | `losesOldBoundary` | A strict comparison loses an earlier match at an unchanged cutoff. |
| [F# incomes](../tests/fsharp/IncomeLists.fs) | `salaryCapTwice` | Capping every salary a second time leaves each amount unchanged. |
| [F# sets](../tests/fsharp/Collections.fs) | `equalCountsAreInsufficient` | Two singletons (sets with one element) can hold different IDs. |
| [C# sets](../tests/csharp/HashSetChecks.cs) | `ToggleTwice` | Toggling the same IDs twice restores the original membership when the inputs are separate. |
| [C# sets](../tests/csharp/HashSetChecks.cs) | `SameCountStillWrites` | Replacing one ID by another changes a protected set without changing its count. |

## Order histories

An order starts in `Pending`. Can a customer ship it without ever sending
`Pay`? The [C#](../tests/histories/Orders.cs) and [F#](../tests/histories-fsharp/Orders.fs)
specs check the actual transition function, which takes a state and a command
and returns the next state. Both versions check the same rule.

```csharp
[StateMachine(nameof(Apply), nameof(Status.Pending), nameof(Command.Pay))]
static bool ShipmentRequiresPayment(Status state, bool paymentSeen) =>
    state != Status.Shipped || paymentSeen;
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/histories-fsharp/Orders.fs"
[<StateMachine(nameof apply, nameof Status.Pending, nameof Command.Pay)>]
let shipmentRequiresPayment (state: Status) paymentSeen =
    state <> Status.Shipped || paymentSeen
```

`paymentSeen` is true once a `Pay` command has been sent. The rule reads "if the
order is shipped, a payment was seen." It is checked over all finite command
histories, meaning every sequence of commands of any length.

### Run the payment check

Run any version from the repository root. In C#:

```sh
dotnet build tests/histories -c Release
dotnet prove tests/histories/bin/Release/net10.0/Specs.dll --only ShipmentRequiresPayment
```

In F#, with enums for status and command:

```sh
dotnet build tests/histories-fsharp -c Release
dotnet prove tests/histories-fsharp/bin/Release/net10.0/Specs.dll --only shipmentRequiresPayment
```

The [F# discriminated union version](../tests/histories-unions/Orders.fs)
uses named cases for both status and command. The last command below ignores the
written rules. It asks the prover to discover rules from the unannotated
transition, starting from `Pending`, and to print them as specs.

```sh
dotnet build tests/histories-unions -c Release
dotnet prove tests/histories-unions/bin/Release/net10.0/Specs.dll --only shipmentRequiresPayment
dotnet prove tests/histories-unions/bin/Release/net10.0/Specs.dll --only apply --suggest --suggest-initial Pending --suggest-specs
```

All three payment checks should report `proved (all finite histories)`. The
discovery output includes the same rule in words: `Reaching Shipped requires Pay.`

### Reproduce a failure

Replace the name after `--only` with `UnpaidShipment` in C# or
`unpaidShipment` in F#. These specs check a faulty transition, where a retry
restores a cancelled order to `Paid`. The checker finds a history that exploits
this mistake.

```text
history = [Cancel, Retry, Ship], state = Shipped, Pay seen = false
```

The customer cancels, retries and ships. The order went through `Paid` without a
`Pay` command.

The failure examples intentionally exit with code 1. The [state machine
guide](topics/state-machines.md) explains the rules, the history flag
and the exploration limit. To write both a transition check and a history check
from scratch, [trace an order retry](how-to/check-order-history.md).

## Expense approval

A company has one rule: nobody approves their own expense. The approval step
compares the approver with the person who submitted the expense:

```csharp no-check reason="Excerpt from examples/expenses/failing/Expenses.cs"
(Pending p, Approve a) when a.User != p.SubmittedBy =>
    new Approved(p.Owner, ApprovedBy: a.User),
```

Alice can't submit an expense and then approve it. Is there another way for her
to approve her own? Run the check from the repository root:

```sh
dotnet build src/DotNetProve -c Release
dotnet build examples/expenses/failing -c Release
dotnet src/DotNetProve/bin/Release/net10.0/DotNetProve.dll examples/expenses/failing/bin/Release/net10.0/Expenses.dll
```

It fails and exits with code 1. The report gives the commands that break the rule:

```text
history = [Submit(0), Reject, Resubmit(1), Approve(0)], state = Approved(0, 0)
```

Alice (user 0) submits, the expense is rejected and Bob (user 1) resubmits it. The
last submitter is now Bob, so Alice can approve an expense that is still hers.

The [fixed version](../examples/expenses/fixed/Expenses.cs) also requires
`a.User != p.Owner`. Replace `failing` with `fixed` in the last two commands and
look for `proved (all finite histories)`. The
[example's README](../examples/expenses/README.md) walks through the code and
explains what the proof leaves out.

## F# bank

The [bank](../examples/bank/Bank.fs) models accounts with a balance cap, a daily
withdrawal limit and a freeze. A transfer pays a fee to a third account. For a
smaller example that shows how fees affect the remaining allowance, start with
[a single withdrawal](how-to/check-withdrawals.md).

```sh
dotnet build examples/bank -c Release
dotnet prove examples/bank/bin/Release/net10.0/Bank.dll
```

Here is part of the report.

```text
ok   transfer (nint 64): proved (with the contracts of Bank/Account::Deposit, Bank/Account::Withdraw)
ok   otherAccountsUntouched (nint 64): proved (with the contracts of Bank::transfer)
ok   frozenStays (nint 64): proved (with the contracts of Bank::transfer, Bank/Account::Freeze)
ok   enoughMeansDone (nint 64): fails, as it must: returns false at Bank::enoughMeansDone when x = 1 (0x1), a = { balance = 2, withdrawnToday = 0, dailyLimit = 1, frozen = false }, ...
```

The first three lines are proofs. "With the contracts of" names the methods
whose contracts the proof relies on. Each of those has its own line in the
report.

- The contract for `transfer` says where every cent goes.
- `otherAccountsUntouched` checks that a transfer leaves a fourth account alone.
- `frozenStays` checks that a frozen account pays nothing.

The spec `enoughMeansDone` claims that if account `a` can afford `x`, the
transfer goes through. That is wrong, because the spec charges a fee of 100, and
the fee counts against the balance and the daily limit too. In the counterexample
above, account `a` has 2 and may withdraw 1 today. It can afford to send 1, but not
the 101 that the transfer takes with the fee. Your run may show other numbers. The check
reports `ok` because [`[<ProveFails>]`](specs.md) tells the prover to expect a
counterexample.

## C# quicksort

[QuickSort.cs](../examples/quicksort/QuickSort.cs) sorts a non-null `byte[]` of any length in place.
Its public method, `SortAll`, checks two properties.

```csharp
Prove.EnsuresPermutation(a);
Contract.Ensures(Contract.ForAll(0, a.Length, i => i == 0 || a[i - 1] <= a[i]));
```

1. Each byte occurs exactly as often as it did on entry.
2. The result is in ascending order.

You need both. Changing `[1, 1, 2]` into `[1, 2, 2]` would satisfy the second
and fail the first, as [LostDuplicate](../tests/csharp/ForAll.cs) demonstrates.
For a smaller version of the same problem, [check a two-element
swap](how-to/preserve-duplicates.md).

```sh
dotnet build examples/quicksort -c Release
dotnet prove examples/quicksort/bin/Release/net10.0/QuickSort.dll
```

Look for `proved` on `SortAll`, `Sort` and `Partition`.

### How the proof works

You can skip this unless you want to prove a recursive algorithm of your own.

- **Keeping values on the right side.** `Partition` places the original pivot
  between the two ranges. Each recursive sort carries lower and upper bounds, so
  it can prove that its elements stay on the correct side of the pivot.
- **Leaving the rest of the array alone.** Both methods declare
  `Prove.Modifies(a, lo, hi)`, which says that the call changes only that range.
  Each recursive call can then rely on the pivot and the other partition staying
  untouched when they lie outside the call's range.
- **Stopping.** Each recursive call decreases the range length. This proves
  termination in the model, meaning that the recursion can't go on forever.

Deep recursion can still exhaust the runtime stack, especially with an already
sorted array and a first-element pivot. The proof doesn't cover stack size.

## C# algorithms

Follow the [LeetCode 75 study plan](leetcode/index.md) for problem-by-problem walkthroughs and proof results.

The [algorithm examples](../examples/algorithms/README.md) keep the implementation,
proof and runtime checks in separate files. Try a linked list reversal and
a comparison of letter frequencies with the [example command](leetcode/index.md#run-a-proof).

```sh
dotnet prove example ReverseList
dotnet prove example CloseStrings
```

Each command runs the C# and F# implementations against the same runtime
checks and verifies the named specs at both native integer widths
(32-bit and 64-bit). A missing or skipped spec fails the run.
For other projects in the table, see the [manual build instructions](../examples/algorithms/README.md).

| Project | What the spec asks |
| --- | --- |
| [MergeAlternately](../examples/algorithms/MergeAlternately/Proof.cs) | Does every character reach its [correct position in the returned string](leetcode/merge-strings-alternately.md)? |
| [GcdOfStrings](../examples/algorithms/GcdOfStrings/Proof.cs) | Is the answer the [longest block that builds both words](leetcode/greatest-common-divisor-of-strings.md)? |
| [KidsWithCandies](../examples/algorithms/KidsWithCandies/Proof.cs) | Does [each returned flag](leetcode/kids-with-the-greatest-number-of-candies.md) correctly include ties? |
| [CanPlaceFlowers](../examples/algorithms/CanPlaceFlowers/Proof.cs) | Does the [greedy planting](leetcode/can-place-flowers.md) fit as many flowers as any legal plan? |
| [ReverseVowels](../examples/algorithms/ReverseVowels/Proof.cs) | Do [vowel sources run in reverse order](leetcode/reverse-vowels-of-a-string.md) while other characters stay fixed? |
| [ReverseWords](../examples/algorithms/ReverseWords/Proof.cs) | Does [each word land at the correct offset](leetcode/reverse-words-in-a-string.md) with exactly one separating space? |
| [ProductExceptSelf](../examples/algorithms/ProductExceptSelf/Proof.cs) | Does the [product at each index](leetcode/product-of-array-except-self.md) omit exactly that factor? |
| [IncreasingTriplet](../examples/algorithms/IncreasingTriplet/Proof.cs) | Can the method [find any increasing triple](leetcode/increasing-triplet-subsequence.md) without accepting a tie? |
| [StringCompression](../examples/algorithms/StringCompression/Proof.cs) | Does [each run](leetcode/string-compression.md) occupy the correct interval in the compressed prefix? |
| [MoveZeroes](../examples/algorithms/MoveZeroes/Proof.cs) | Does [each nonzero value](leetcode/move-zeroes.md) keep its rank, with only zeroes left in the suffix? |
| [IsSubsequence](../examples/algorithms/IsSubsequence/Proof.cs) | Can [a greedy scan](leetcode/is-subsequence.md) miss a valid match? |
| [MaxArea](../examples/algorithms/MaxArea/Proof.cs) | Does [discarding the shorter wall](leetcode/container-with-most-water.md) preserve the maximum area? |
| [KSumPairs](../examples/algorithms/KSumPairs/Proof.cs) | Does [each new number](leetcode/max-number-of-k-sum-pairs.md) increase the pair count by exactly the change in the optimum? |
| [MaxAverage](../examples/algorithms/MaxAverage/Proof.cs) | Does [the returned average](leetcode/maximum-average-subarray-i.md) use the largest sum of a full window? |
| [MaxVowels](../examples/algorithms/MaxVowels/Proof.cs) | Does [a maximizing substring](leetcode/maximum-number-of-vowels-in-a-substring-of-given-length.md) have the reported vowel count? |
| [LongestOnes](../examples/algorithms/LongestOnes/Proof.cs) | Can [the best affordable length](leetcode/max-consecutive-ones-iii.md) survive an unaffordable final window? |
| [DeleteOne](../examples/algorithms/DeleteOne/Proof.cs) | Does [one mandatory deletion](leetcode/longest-subarray-of-1s-after-deleting-one-element.md) leave the longest possible run? |
| [LargestAltitude](../examples/algorithms/LargestAltitude/Proof.cs) | Does [the highest point](leetcode/find-the-highest-altitude.md) include the start when the whole ride stays below zero? |
| [PivotIndex](../examples/algorithms/PivotIndex/Proof.cs) | Does [the first pivot](leetcode/find-pivot-index.md) balance both sums and exclude every earlier tie? |
| [FindDifference](../examples/algorithms/FindDifference/Proof.cs) | Does [each returned row](leetcode/find-the-difference-of-two-arrays.md) contain each qualifying value exactly once? |
| [UniqueOccurrences](../examples/algorithms/UniqueOccurrences/Proof.cs) | Does [a repeated frequency](leetcode/unique-number-of-occurrences.md) always belong to two distinct values that actually occur? |
| [CloseStrings](../examples/algorithms/CloseStrings/Proof.cs) | Does the answer match equality of letter sets and frequency multisets? |
| [EqualPairs](../examples/algorithms/EqualPairs/Proof.cs) | Does every matching row and column contribute exactly one to the count? |
| [TwoSum](../examples/algorithms/TwoSum/Proof.cs) | Do two distinct indices [identify a valid pair](topics/loops.md#dictionary-lookups-in-a-loop) whenever one exists? |
| [HouseRobber](../examples/algorithms/HouseRobber/Proof.cs) | Can a nonadjacent selection achieve the returned total, and can any legal selection earn more? |
| [MergeSortedArray](../examples/algorithms/MergeSortedArray/Proof.cs) | Does the merge preserve [order and multiplicity](topics/loops.md#merging-and-compacting-sorted-arrays), that is, how often each value occurs? |
| [NumberOfIslands](../examples/algorithms/NumberOfIslands/Proof.cs) | Does the traversal [count each component](topics/prefix-sets-and-grids.md#counting-connected-components) (each connected island) exactly once? |
| [Trie](../examples/algorithms/Trie/Proof.cs) | Do [exact and prefix searches](topics/prefix-sets-and-grids.md#prefix-sets) agree with every prior insertion? |
| [ReverseList](../examples/algorithms/ReverseList/Proof.cs) | Does the result visit every [original node](topics/linked-lists.md#linked-node-identity-and-order) in reverse order? |
| [SortLinks](../examples/algorithms/SortLinks/Proof.cs) | Does a [recursive merge sort](topics/linked-lists.md#sorting-a-linked-list) return the same nodes in key order? |

The [validation experiment](../examples/algorithms/Validation/README.md)
also runs faulty versions against unchanged specs. It records unsupported
cases and timeouts separately.
