# Recursion, loops and arrays

Choose **C#** or **F#** on any example with tabs to switch all paired examples
on this page. Examples specific to one language stay visible, including
[F# list induction](#f-list-induction) and [C# linked nodes](#linked-node-identity-and-order).

See [writing specs](specs.md) for project setup. The [quicksort example](examples.md#c-quicksort)
combines recursion, bounds on array writes and a proof that no elements are lost.

| What do you need to prove? | Start here |
| --- | --- |
| A function eventually returns | [Recursion](#recursion) or [F# list induction](#f-list-induction) |
| Every element meets a rule | [Quantifiers](#quantifiers) and [array predicates](#array-predicates) |
| A flood fill counts each connected region once | [Binary grids](#counting-connected-components) |
| A running total stays valid | [Invoice totals](#invoice-totals), [array folds](#folds-over-arrays), [list folds](#folds-over-lists) or [record accumulators](#record-accumulators) |
| A sequence of commands obeys policy | [Order state machines](#order-state-machines) |
| Each iteration makes progress | [Loop invariants](#loop-invariants-and-termination) and [nested loops](#nested-loops) |
| An update preserves other elements | [Array writes](#array-frame-conditions) and [permutations](#permutations-of-byte-arrays) |

The C# and F# examples assume [nullable checking](specs.md#nullable-annotations)
is enabled with `<Nullable>enable</Nullable>` in the project file.
For examples that use `Contract`, import `System.Diagnostics.Contracts`
and [define `CONTRACTS_FULL`](specs.md#set-up-contracts) in the proof build.

## Recursion

To prove the sum of the integers from 1 through `n`, start with the base
case. When `n` is zero, the sum is zero. For a positive `n`, the prover
uses the function's own `Ensures` for the sum through `n - 1` without
running the body again. Adding `n` gives the promised result.

This induction works because the recursion ends. At each recursive call,
`Prove.Decreases` requires the measure to stay nonnegative and get smaller.
The proof covers every `n` from 0 through 1000 without unrolling the calls.

```csharp
public static int Sum(int n)
{
    Prove.Decreases(n);
    Contract.Requires(n >= 0 && n <= 1000);
    Contract.Ensures(Contract.Result<int>() == n * (n + 1) / 2);
    return n == 0 ? 0 : n + Sum(n - 1);
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

let rec sum (n: int) : int =
    Prove.Decreases(int64 n)
    Contract.Requires(n >= 0 && n <= 1000)
    Contract.Ensures((Contract.Result<int>() = n * (n + 1) / 2))
    if n = 0 then 0 else n + sum (n - 1)
```

Without a measure a method that calls itself forever could "prove" any postcondition.
See the failing examples in [C#](../tests/csharp/Recursion.cs) and
[F#](../tests/fsharp/Recursion.fs).

For **mutual recursion**, every call in the cycle must decrease the measure. For example,
`even n` and `odd n` can each use `Prove.Decreases(int64 n)` when they call each other
with `n - 1` for positive `n`. Each measure is a single signed 64-bit integer. The prover
follows contract dependencies even through inline helpers and when using `--only`.

In optimized F# a tail call can compile to argument assignments and a jump to the
start of the method. The prover checks the new arguments against the method's
preconditions and checks the decrease before using the postcondition. It recognizes
unconditional jumps to the start of static, non-generic functions. Methods with
address-taken locals or arguments, annotated loops, switches or locals carried
across basic blocks can still be skipped.

### F# list induction

A recursive F# function with a contract and one immutable list parameter can use
the list length as its measure automatically. For example, this function copies
a list and proves that every element stays in order.

```fsharp
open System.Diagnostics.Contracts

let rec copy (xs: int list) =
    Contract.Ensures(Contract.Result<int list>() = xs)
    match xs with
    | [] -> []
    | h :: t -> h :: copy t
```

The empty case proves the result directly. In the other case, the tail is shorter,
so the proof can use `copy t = t` to establish `h :: copy t = h :: t`. This works for
every supported length. With multiple list parameters, specify the measure explicitly,
for example `Prove.Decreases(int64 xs.Length)`. An explicit measure always takes priority.

For a simple pure recursive helper taking one list and returning an integer, the
prover can also try to prove that its result equals the list length without a contract.

```fsharp
let rec length xs =
    match xs with
    | [] -> 0
    | _ :: tail -> 1 + length tail

[<Prove>]
let lengthCorrect (xs: int list) = length xs = xs.Length
```

The prover checks this conjecture on a fresh symbolic list before using it. This
inference covers simple pattern matches, list reads and integer addition or subtraction.
When the conjecture fails, the prover falls back to ordinary inlining. For other
properties, write an explicit contract. See [Induction.fs](../tests/fsharp/Induction.fs)
for examples including mutual recursion, accumulators and reversing a list twice.
A proof of termination does not guarantee enough runtime stack space.

## Quantifiers

`Contract.ForAll` checks every index in a range. `Contract.Exists` checks
whether at least one index qualifies. Both include the lower bound and
exclude the upper bound. On an empty range, `ForAll` is true and `Exists` is false.

To check whether a suffix is sorted, compare each element with its
successor. The last element has no successor, so the predicate accepts
that index without reading past the end.

```csharp
public static bool Sorted(int[] a, int from)
{
    Contract.Requires(from >= 0 && from <= a.Length);
    Prove.Decreases((long)a.Length - from);
    Contract.Ensures(Contract.Result<bool>()
        == Contract.ForAll(from, a.Length, i => i == a.Length - 1 || a[i] <= a[i + 1]));
    if (from >= a.Length - 1) return true;
    return a[from] <= a[from + 1] && Sorted(a, from + 1);
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

let rec sorted (a: int[]) (from: int) =
    Contract.Requires(from >= 0 && from <= a.Length)
    Prove.Decreases(int64 a.Length - int64 from)
    Contract.Ensures(Contract.Result<bool>() =
        Contract.ForAll(from, a.Length, fun i ->
            i = a.Length - 1 || a.[i] <= a.[i + 1]))
    if from >= a.Length - 1 then true
    else a.[from] <= a.[from + 1] && sorted a (from + 1)
```

The recursive call checks a shorter suffix. Its postcondition covers all
remaining pairs, so the proof works for arrays of any length. You can
also nest quantifiers to compare each element with every later element
or use `Contract.Result<T>()` inside the predicate. See the
[C#](../tests/csharp/ForAll.cs) and [F#](../tests/fsharp/ForAll.fs) tests.

### Quantifiers in postconditions

In an `Ensures`, use `Contract.OldValue(a[i])` inside `ForAll` or `Exists` to read the element
as it was on entry to this call. For example, clearing a suffix can leave the prefix untouched:

```csharp
public static void ClearFramed(int[] a, int from)
{
    Contract.Requires(from >= 0 && from <= a.Length);
    Prove.Decreases((long)a.Length - from);
    Contract.Ensures(Contract.ForAll(0, from, i => a[i] == Contract.OldValue(a[i])));
    Contract.Ensures(Contract.ForAll(from, a.Length, i => a[i] == 0));
    if (from == a.Length) return;
    a[from] = 0;
    ClearFramed(a, from + 1);
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

let rec clearFramed (a: int[]) (from: int) =
    Contract.Requires(from >= 0 && from <= a.Length)
    Prove.Decreases(int64 a.Length - int64 from)
    Contract.Ensures(Contract.ForAll(0, from, fun i ->
        a.[i] = Contract.OldValue(a.[i])))
    Contract.Ensures(Contract.ForAll(from, a.Length, fun i -> a.[i] = 0))
    if from < a.Length then
        a.[from] <- 0
        clearFramed a (from + 1)
```

The recursive call starts **after** the write. Its first postcondition preserves the zero
at `from`, so the caller can prove the entire suffix is zero. Without that postcondition,
the recursive call could change the element again.

### Index expressions and bounds

The index can be an expression, as in `Contract.OldValue(a[hi - 1 - (i - lo)])` in the
[reversal proof](../tests/csharp/ForAll.cs). Keep the operand to array reads, arguments,
captured values and simple arithmetic. Calls, predicate locals and branches inside the
operand are skipped as unsupported. A guard outside it, such as
`i == k || a[i] == Contract.OldValue(a[i])`, works.

How: the lambda's body is run once on a fresh index, and the result is a quantifier over it. Z3 is
asked first with each quantifier replaced by a Boolean that is held only by its instances at the
indices in play (every bound, and each quantifier's witness): a weaker question, so its "no
counterexample" holds for the real one, and the fast bit-vector solver settles it. What that
can't settle is asked again with the real quantifiers; "unknown" fails the proof, it is never
taken as proved.

As in .NET, a range given backwards (`ForAll(1, 0, ...)`) throws, and is reported. Limits: the
lambda must capture something (one that captures nothing is cached in a static field, which the
prover refuses); it must not write memory; it captures arrays and values (not spans, which C#
can't capture: copy the span's facts into a `Requires` over an array, or use `Prove.UpTo`); the
index is an `int`. `ForAll<T>(IEnumerable<T>, ...)` isn't read.

## Array predicates

For an array of numbers or records of any length, C# `All` and `Any` and F# `Array.forall` and
`Array.exists` can express a rule directly on the elements. For example, an
order passes a per-line credit check exactly when no line exceeds the limit.

```csharp
[Prove]
static bool WithinLimit(int[] amounts, int limit, int i)
{
    Prove.Assume(i >= 0 && i < amounts.Length);
    return !amounts.All(x => x <= limit) || amounts[i] <= limit;
}
```

<div class="fs-alt"></div>

```fsharp
[<Prove>]
let withinLimit (amounts: int[]) (limit: int) (i: int) =
    Prove.Assume(i >= 0 && i < amounts.Length)
    not (Array.forall (fun x -> x <= limit) amounts) || amounts.[i] <= limit
```

With [nullable checking enabled](specs.md#nullable-annotations), `int[]` already
requires a non-null array in both languages. The assumption selects a valid
index. The proof shows that if every amount passes the check, the amount
at any such index is within the limit. The [C#](../tests/csharp/ArrayPredicates.cs) and
[F#](../tests/fsharp/ArrayPredicates.fs) tests also use decimal amounts.

On an empty array, `All` and `Array.forall` return true, while `Any` and
`Array.exists` return false. LINQ's parameterless `Any()` checks for a nonempty
array. A predicate can capture a limit or other values. It must be read-only.
Put assumptions and `Prove.UpTo` bounds outside the predicate.
The bound must be a nonnegative constant. Zero still checks empty inputs.
The prover checks for exceptions only up to and including the first element
that decides the result. For example, `a.Any(x => checked((byte)x) == 0)`
returns true for `[0, 256]` and throws for `[256, 0]`. In the second case
the prover reports the overflow. A false return needs its own input, such
as `[1]`. See the [checked predicate tests](../tests/conversions/PredicateCasts.cs).

Use a lambda defined at the call site. If it calls LINQ `Any` or `All` with
another predicate, the prover reports `nested collection predicates`. It
cannot yet check which inner calls run or what effects they have.

General enumerable sources and LINQ pipelines are unsupported. F# may compile
these calls into loops. The prover recognizes the standard optimized loops
with simple predicates. Other loop shapes use the usual bounded execution.
The restriction on reading
array elements in object invariants still applies, since aliases can change them.

### Invoice lines as records

> DotNetProve 0.1.6 and earlier require explicit checks for null elements.
> To try this example with those versions installed, [run the prover from source](cli.md#run-from-source).

With nullable checking enabled, a `Line[]` parameter promises that every
line is present. The predicate can focus on the pricing rules. Using an
arbitrary index proves that any line you select has a positive quantity
and a nonnegative unit price.

```csharp
public sealed record Line(int Quantity, int UnitPrice);

[Prove]
static bool ValidInvoice(Line[] lines, int i)
{
    Prove.Assume(i >= 0 && i < lines.Length);
    Prove.Assume(lines.All(x => x.Quantity > 0 && x.UnitPrice >= 0));
    return lines[i].Quantity > 0 && lines[i].UnitPrice >= 0;
}
```

<div class="fs-alt"></div>

```fsharp
type Line = { Quantity: int; UnitPrice: int }

[<Prove>]
let validInvoice (lines: Line[]) (i: int) =
    Prove.Assume(i >= 0 && i < lines.Length)
    Prove.Assume(lines |> Array.forall (fun x -> x.Quantity > 0 && x.UnitPrice >= 0))
    lines.[i].Quantity > 0 && lines.[i].UnitPrice >= 0
```

The caller must fill every slot before passing the array as `Line[]`.
Both `new Line[3]` and `Array.zeroCreate<Line> 3` start with three null
slots. DotNetProve reports a missing line even if the called method reads
only the first slot.

If missing lines are valid inputs, use `Line?[]` in C# or `(Line | null)[]`
in F# and check for null before reading a field. See
[nullable annotations](specs.md#nullable-annotations).

The [C#](../tests/csharp/BusinessArrays.cs) and
[F#](../tests/fsharp/BusinessArrays.fs) tests also total paid decimal
charges, copy struct entries and fold over approved payments. See the
[layout and mutation limits](support.md#arrays-and-spans).

## Invoice totals

For integer cents, widen each line to 64 bits before adding it. These
examples prove that the total is nonnegative and cannot overflow for
**any array length**.

```csharp
[Prove]
static bool TotalCents(int[] cents)
{
    Prove.Assume(cents.All(x => x >= 0));
    return cents.Sum(x => (long)x) >= 0;
}
```

<div class="fs-alt"></div>

```fsharp
[<Prove>]
let totalCents (cents: int[]) =
    Prove.Assume(Array.forall (fun x -> x >= 0) cents)
    (cents |> Array.sumBy int64) >= 0L
```

Use LINQ `Sum()` or `Sum(selector)` in C# and `Array.sum` or `Array.sumBy`
in F#. For records, project a numeric field or expression. Supported totals are `int`,
`long` and `decimal`. Use a simple read-only projection. The prover
recognizes standard optimized F# loops. Other loops use the usual
bounded execution.

* For up to eight elements the prover checks the additions in order,
  including decimal rounding and intermediate overflow. An empty array
  totals zero without running the selector. Decimal sums require a proven
  length bound of eight or less.
* For larger or unbounded integer arrays the prover checks that each
  projected value times the length fits the result type. This covers
  partial sums even when LINQ groups additions into vector lanes. The
  total lies between the smallest and largest such products. These bounds
  can prove limits, but can miss cancellation between charges and refunds.
  An inconclusive bound produces a skip.

The [C#](../tests/csharp/ArraySums.cs) and [F#](../tests/fsharp/ArraySums.fs)
tests include decimal fees, discounts, and a refund that arrives too late
to prevent overflow.

## Folds over arrays

Suppose a payment should reduce a balance only when it is positive and
does not exceed the amount remaining. The following specs prove that
**no sequence of payments can overdraw the account**. They take a
nonnegative opening balance and place no bound on the array length.

```csharp
[Prove]
static bool PaymentsNeverOverdraw(int balance, int[] payments)
{
    Prove.Assume(balance >= 0);
    return payments.Aggregate(balance, (remaining, payment) =>
        payment > 0 && payment <= remaining ? remaining - payment : remaining) >= 0;
}
```

<div class="fs-alt"></div>

```fsharp
[<Prove>]
let paymentsNeverOverdraw (balance: int) (payments: int[]) =
    Prove.Assume(balance >= 0)
    payments
    |> Array.fold (fun remaining payment ->
        if payment > 0 && payment <= remaining then
            remaining - payment
        else
            remaining
    ) balance
    |> fun finalBalance -> finalBalance >= 0
```

The opening balance is the **seed**. An empty array returns it unchanged.
On a nonempty array, each step receives the previous balance and the next
payment, in order. For this example the prover infers that the remaining
balance stays between zero and the seed. It checks one arbitrary step
under those bounds. Subtracting an accepted payment preserves both bounds,
and rejecting a payment leaves the balance unchanged. Induction extends
that argument to every prefix of the array.

### Bounds and supported accumulators

For arrays proved to have at most eight elements, the prover executes
each step symbolically. This can give a concrete counterexample. For
example, always subtracting payments of 4 and 7 from a balance of 10
leaves −1. For longer or unbounded arrays it tries bounds involving the
seed, zero and the number of items processed. Each candidate holds at
the start. When a candidate fails or times out, the prover drops it
and rechecks the others with the weaker assumptions. It also checks
operations such as division and checked addition at each possible step,
even when the caller discards the final value.

Use an array of numbers, enums or records and a read-only function. The
accumulator can be an `int`, `long`, `decimal`, `bool`, [CLR enum](#order-state-machines)
or [record](#record-accumulators). Put assumptions before the fold.
The supported LINQ overload takes a seed and a two-argument function. F#
can emit either a call or an optimized loop. Other loop shapes use
ordinary bounded execution. If the inferred bounds allow a failure that
might be unreachable, the prover reports a skip. For a custom invariant,
write a [loop with an explicit invariant](#loop-invariants-and-termination).

See the [C#](../tests/csharp/ArrayFolds.cs) and [F#](../tests/fsharp/ArrayFolds.fs)
specs for decimal payments, counting accepted lines and accumulating
32-bit credits in a 64-bit total.

## Folds over lists

The same payment rule works with a C# `List<int>` or an F# `int list`.
Both specs apply only positive payments that fit the remaining balance.
For a mutable C# list, the prover includes prior changes to its count and
elements at the call site.

```csharp
[Prove]
static bool ListPayments(int balance, List<int> payments)
{
    Prove.Assume(balance >= 0 && payments.GetType() == typeof(List<int>));
    return payments.Aggregate(balance, (left, p) => p > 0 && p <= left ? left - p : left) >= 0;
}
```

<div class="fs-alt"></div>

```fsharp
[<Prove>]
let listPayments (balance: int) (payments: int list) =
    Prove.Assume(balance >= 0)
    let remaining =
        payments |> List.fold (fun left p ->
            if p > 0 && p <= left then left - p else left) balance
    remaining >= 0
```

In F#, you can also filter the list before folding. This example sums
only positive credits and checks that the 64-bit total stays nonnegative.

```fsharp
[<Prove>]
let filteredCredits (payments: int list) =
    payments
    |> List.filter (fun p -> p > 0)
    |> List.fold (fun total p -> Checked.(+) total (int64 p)) 0L
    |> fun total -> total >= 0L
```

These folds process elements from left to right and return the seed
when no elements qualify. The [array fold rules](#folds-over-arrays)
for accumulators and induction apply here too. The eight-item threshold
uses the source length before filtering. Use a read-only folder.
F# `List.filter` evaluates its predicate eagerly. Both a
match and a miss lead to the next element. A checked cast that overflows
stops the filter, even when the caller ignores the resulting list.

A subclass of `List<T>` can change what LINQ enumerates while leaving
`Count` and the indexer unchanged. For a list parameter, guard the call
with `xs.GetType() == typeof(List<int>)`, using the actual element type.
This limits the proof to ordinary lists. A list created with `new List<T>()` already has the exact type. F# immutable lists
need no such guard. A folder that changes the list is unsupported.

See the [C#](../tests/csharp/ListFolds.cs) and [F#](../tests/fsharp/ListFolds.fs)
specs for order-sensitive calculations, counting and counterexamples.

### Higher-order folds in F#

A helper can take the folder itself or a predicate called by the folder.
The prover follows the concrete closure supplied by the caller. This
[counting example](../tests/functions-fsharp/HigherOrder.fs) checks both
bounds and integer overflow for every list length, including zero.

```fsharp
let countList (accept: int -> bool) (xs: int list) =
    List.fold (fun n x -> if accept x then n + 1 else n) 0 xs

[<Prove; NoOverflow>]
let capturedPredicate limit (xs: int list) =
    let n = countList (fun x -> x >= limit) xs
    n >= 0 && n <= xs.Length
```

`List.foldBack` and `Array.foldBack` visit the last element first and pass
the element before the accumulator. For example, folding
`fun x n -> n * 10 + x` over `[1; 2; 3]` from `4` gives `4321`.
Use an order-sensitive example like this to catch a reversed traversal.

With a concrete input of up to eight elements and a scalar accumulator,
the prover can execute callbacks in order and track writes to captured
variables. Induction over longer inputs carries only the accumulator.
Move changing state into that accumulator and put justified assumptions
before the fold. A skipped callback leaves the property unresolved.

### Checking a list pipeline

A live unit scores one hit when its power exceeds the target's armor.
The [pipeline tests](../tests/functions-fsharp/Pipelines.fs) partially
apply the armor argument before mapping over the surviving units.

```fsharp
type UnitStats = { Hp: int; Power: int }

let isAlive unit = unit.Hp > 0
let calculateDamage armor unit = if unit.Power > armor then 1 else 0

let damageFromUnits armor units =
    units
    |> List.filter isAlive
    |> List.map (calculateDamage armor)
    |> List.fold (+) 0

[<Prove; NoOverflow>]
let damageBounds armor units =
    let n = damageFromUnits armor units
    n >= 0 && n <= units.Length
```

The bound holds for every list length. An implementation that always
returns zero would pass it too. Check a single unit against the exact
rule, including equal power and armor, and repeat a live unit to check
that both occurrences count.

Evaluation order matters. Filtering out zero before mapping `fun x -> 6 / x`
avoids division by zero. Mapping first still evaluates zero, even if a
later stage ignores the result. By contrast, `List.tryFind` stops at the
first match. Test a miss, two different matches and a later element that
would throw if visited. The same short-circuit rule applies to the first
true result of `List.exists` and the first false result of `List.forall`.

### Filtering records by a total

To find and fix a missing boundary case, start with
[the income cutoff guide](how-to/check-income.md). The example below
explains why the corrected check works for long lists.

An F# list can hold people who each have their own list of incomes. The
[executable specs](../tests/fsharp/IncomeLists.fs) use both cases when
calculating a person's total.

```fsharp
type Income = Freelancer of decimal | Salary of decimal
type Person = { Name: string; Incomes: Income list }

let amount = function
    | Freelancer value | Salary value -> value

let total person = List.sumBy amount person.Incomes
let eligible people = people |> List.filter (fun p -> total p <= 10_000m)

let inRange income =
    let value = amount income
    value >= 0m && value <= 100_000m

let valid p = List.forall inRange p.Incomes

[<Prove>]
let correctFilter (people: Person list) =
    Prove.Assume(List.forall valid people)
    Prove.IsFilterOf(people, eligible people, fun p -> total p <= 10_000m)

[<Prove>]
let nonnegativeTotal (p: Person) =
    Prove.Assume(valid p)
    total p >= 0m

[<Prove>]
let boundedTotal (p: Person) =
    Prove.Assume(valid p)
    total p <= decimal p.Incomes.Length * 100_000m

[<Prove>]
let monotoneTotal (p: Person) (income: Income) =
    Prove.Assume(p.Incomes.Length < System.Int32.MaxValue)
    Prove.Assume(valid p && inRange income)
    let updated = { p with Incomes = income :: p.Incomes }
    total updated >= total p

let eligibleAt cutoff people =
    List.filter (fun p -> total p <= cutoff) people

[<Prove>]
let raisingCutoff (people: Person list) (lower: decimal) (higher: decimal) =
    Prove.Assume(lower <= higher)
    Prove.Assume(List.forall valid people)
    Prove.IsSubsequenceOf(eligibleAt lower people, eligibleAt higher people)
```

Both lists can have any length representable by a nonnegative `Int32`.
The example assumes each income is between 0 and 100,000 inclusive.
Use a range the application actually guarantees. Removing the assumption
exposes overflow before the comparison, for example with
`[Salary System.Decimal.MaxValue; Freelancer 1m]`.

#### What the filter must preserve

`Prove.IsFilterOf(source, result, predicate)` checks that the result contains
every matching input in order, once per occurrence. A `List.forall` check
on the result alone would pass if the implementation always returned `[]`.
This check catches that error. It also catches a strict `<` at exactly
10,000 and a cutoff of 10,001 that admits an extra person.

The spec shares `total` with the implementation. A mistake in that helper
can affect both sides. The separate `mixedAtLimit` and `mixedAboveLimit`
specs check concrete amounts from both cases independently.

You can also check the helper itself with a single record as input. Use
a named predicate such as `inRange` so the optimized `List.forall` loop
has a simple body.

#### Bounds on individual payments

`nonnegativeTotal` and `boundedTotal` cover empty lists and every
supported length. Only `monotoneTotal` needs room for one more element. Adding a valid income can
leave the total unchanged, for example if the new amount is zero.
Prepending changes the starting balance before the same sequence of
additions. Each rounded addition preserves the ordering of the two
balances. Decimal rounding can make `total updated` differ from
`amount income + total p`.

For the optimized loop in `total`, the prover checks that the projection
returns the decimal payload of either case and that each amount has
magnitude at most `C = floor(Decimal.MaxValue / Int32.MaxValue)`.
The running total starts at zero. If its magnitude after `k` items is at
most `k * C`, adding the next amount keeps it within `(k + 1) * C`.
The endpoints are representable whole numbers, so decimal rounding
preserves the bound. This proves safety by induction.

#### How the prover models totals

The prover then tries zero and whole-number literals as tighter bounds.
It checks each candidate on an arbitrary element under the assumptions.
Here the resulting interval after `k` elements is `[0, k * 100_000]`.
The same reasoning applies to an optimized
`List.fold (fun sum i -> sum + amount i) 0m incomes`. The
`sameOrderedTotal` spec compares both implementations on the same record.
Changing the freelance case to return `-f` breaks nonnegativity.
A single `Freelancer 1m` is enough to reproduce the failure.

Repeated reads of the same person's immutable list share the same ordered
total. The bound can admit totals that no input produces. The prover
checks for an actual single-income counterexample before reporting such
a failure and otherwise leaves the claim open.

For a proven inner length of at most eight, the prover can instead check
each addition exactly, including rounding and overflow. If neither
approach applies, it can still refute a claim with up to two incomes.

### Raising a filter cutoff

Suppose a policy change raises the income limit. Everyone who qualified
before should still qualify, in the same order, including repeated entries.
Newly eligible people can appear anywhere in the result. Use
`Prove.IsSubsequenceOf(required, result)` with the old selection first.

The [`raisingCutoff` spec](../tests/fsharp/IncomeLists.fs) above compares
`eligibleAt lower people` with `eligibleAt higher people` under the assumption
`lower <= higher`.

For filters of the same input, the prover checks an arbitrary source
position. If the earlier filter kept that position, the later filter must
keep it too. The same ordered total is used in both comparisons. This
covers every supported list length and includes equal cutoffs. Replacing
`<=` with `<` in the second filter can drop someone earning exactly
10,000 when both cutoffs are 10,000.

At runtime the helper scans the result from left to right, consuming
each required value at its first match using F# structural equality.
For instance, `[1; 1; 2]` is a subsequence of `[1; 3; 1; 2]` but not of
`[1; 2; 2]`. The prover uses the same scan for separately constructed
lists when both underlying lengths are proved to be at most eight.
This limit also applies when a predicate compares string references,
since it can distinguish records with equal field values.

Returning everyone would pass the monotonicity check. Use
[`Prove.IsFilterOf`](#checking-an-exact-filter) as well to check who
qualifies under each rule.

### Checking an exact filter

Use the [F# annotations](../annotations/Prove.fs) from this checkout. Supply
a pure predicate that states the rule independently of the filter under test.
For example, two filters can implement a single rule.

```fsharp
[<Prove>]
let combinedFilters (xs: int list) limit =
    let result = xs |> List.filter (fun x -> x > 0) |> List.filter (fun x -> x < limit)
    Prove.IsFilterOf(xs, result, fun x -> x > 0 && x < limit)
```

For `xs = [1; -1; 1; 2]` and `limit = 3`, only `[1; 1; 2]` passes.
Dropping a repeated value or reversing the result changes the answer.
The predicate runs on every source element, even if an earlier selection
already disagrees. At runtime the helper compares `List.filter predicate source`
with `result` using F# structural equality.

When the result comes from the same source through `List.filter` and
the predicates give equal answers for equal values, the
prover compares the two selection decisions at each original position.
This works at every supported length, including when the source is itself
filtered. For independently built lists, reversals and concatenations,
the prover can compare the retained elements by position when both
underlying lengths are proved to be at most eight. Longer comparisons
without a common source can be skipped. See the [filter tests](../tests/fsharp/FilterChecks.fs).

### Comparing a list before and after a map

Try [the salary update guide](how-to/check-raise.md) to see which
checks catch a missing raise and which ones still pass.

A payroll change adds 100 to each salary and leaves freelance income
unchanged. A useful first check is that no person's total decreases.
`List.map` preserves positions, so `List.forall2` can compare each
original record with its update.

```fsharp
type Income = Freelancer of decimal | Salary of decimal
type Person = { Name: string; Incomes: Income list }

let amount = function Freelancer value | Salary value -> value
let total p = List.sumBy amount p.Incomes
let inRange i =
    let x = amount i
    x >= 0m && x <= 100_000m
let valid p = List.forall inRange p.Incomes

let raiseSalary = function
    | Salary pay -> Salary (pay + 100m)
    | other -> other

let increaseSalary (p: Person) =
    { p with Incomes = List.map raiseSalary p.Incomes }

[<Prove>]
let salaryIncrease (people: Person list) =
    Prove.Assume(List.forall valid people)
    let updated = people |> List.map increaseSalary
    List.forall2 (fun before after -> total after >= total before) people updated
```

Both lists can have any supported length. The prover checks the update
at an arbitrary income position, including overflow. Starting at zero,
the updated running total stays at least as large as the original after
each corresponding pair of additions. Decimal rounding preserves that
order. A person with no salaries can have exactly the same total.

Changing `pay + 100m` to `pay - 100m` fails for one person with
`[Salary 1m]`. Removing the range assumption exposes overflow at
`Salary System.Decimal.MaxValue`. Mapping is eager, so even a check
of the updated list's length has to account for that exception.

The [income examples](../tests/fsharp/IncomeLists.fs) also check names,
the eligibility cutoff and a cap applied twice. The monotonicity proof
alone would accept an update that did nothing. Use a separate example
like `mixedRaise` to check the actual increase.

For other [pairwise checks](../tests/fsharp/FilterChecks.fs), use a
read-only function and pass the lists in the order the predicate expects.
`List.forall2` stops at the first false pair. It throws for unequal
lengths if it reaches the end of just one list. Two empty lists pass.

## Record accumulators

A payment processor can reject an invalid payment and keep going. To check
the whole batch, track the balance and both counts in one fold.

```csharp
public readonly record struct Summary(int Balance, int Accepted, int Rejected);

[Prove]
static bool SettleList(int initial, List<int> payments)
{
    Prove.Assume(initial >= 0 && payments.GetType() == typeof(List<int>));
    var result = payments.Aggregate(new Summary(initial, 0, 0), (s, p) =>
        p > 0 && p <= s.Balance
            ? new Summary(s.Balance - p, checked(s.Accepted + 1), s.Rejected)
            : new Summary(s.Balance, s.Accepted, checked(s.Rejected + 1)));
    return result.Balance >= 0 && result.Balance <= initial &&
        result.Accepted >= 0 && result.Rejected >= 0 &&
        checked(result.Accepted + result.Rejected) == payments.Count;
}
```

<div class="fs-alt"></div>

```fsharp
type Summary = { Balance: int; Accepted: int; Rejected: int }

[<Prove>]
let settleList (initial: int) (payments: int list) =
    Prove.Assume(initial >= 0)
    let start = { Balance = initial; Accepted = 0; Rejected = 0 }
    let result =
        payments |> List.fold (fun s p ->
            if p > 0 && p <= s.Balance then
                { s with Balance = s.Balance - p; Accepted = Checked.(+) s.Accepted 1 }
            else
                { s with Rejected = Checked.(+) s.Rejected 1 }
        ) start
    result.Balance >= 0 && result.Balance <= initial &&
    result.Accepted >= 0 && result.Rejected >= 0 &&
    Checked.(+) result.Accepted result.Rejected = payments.Length
```

At the start, both counts are zero. Each step increments exactly one
count, so after processing `k` payments their sum is `k`. The prover checks
that equation alongside bounds on each field. Together these facts also
prove the checked addition at the end is safe. If the code ignores zero
payments, the equation fails the step check. If a counter starts at one,
the equation already fails at the seed. Neither case establishes the claim.

The same rules apply to arrays. Use flat structs or sealed records with
`int`, `long`, `bool`, `decimal` or CLR enum fields. Build a new value from the old fields
or use a record update in F# or a C# record struct. A reference seed should
be a fresh, non-null object. Constructors in the step may copy arguments
into fields. Object identity, mutation through aliases, nested records
and types with object invariants are outside this model.

See the [C#](../tests/csharp/RecordFolds.cs) and [F#](../tests/fsharp/RecordFolds.fs)
tests for decimal receipts, a running total with a count, and incorrect
classifications.

## Order state machines

Can a customer ship an order without ever sending a payment command?
[Run the examples](examples.md#order-histories) to compare two versions of
the same workflow. The [C#](../tests/histories/Orders.cs) and
[F#](../tests/histories-fsharp/Orders.fs) transition functions implement
these changes from reachable states.

| Current status | Command | Next status |
| --- | --- | --- |
| Pending | Pay | Paid |
| Pending | Cancel | Cancelled |
| Paid | Ship | Shipped |
| Paid | Refund | Refunded |

Other commands leave the status unchanged. The C# example also has an
`Invalid` state with a transition to `Shipped`. No sequence starting in
`Pending` reaches `Invalid`.

Mark a static Boolean spec with `StateMachine`. Supply the transition
method name, initial state name and, optionally, one command name to track.
The checker reads the compiled step function in the same type or module.
Use a pure, non-generic function with signature `State × Command → State`.
Use CLR enums, F# reference unions, [immutable F# records](#record-states),
C# unions or closed C# record hierarchies. Both states and commands can
[carry data](#guards-and-data-carrying-states). You can mix enum states
with union commands or vice versa. No array or loop is required.

| Spec arguments | What must hold |
| --- | --- |
| `(State state)` | The rule holds in the starting state and after every command. |
| `(State before, Command command, State after)` | Every step from a reachable state satisfies the rule, including steps that leave the state unchanged. |
| `(State state, bool seen)` | The rule holds in the starting state and after every command. The flag `seen` records whether the command named in the third attribute argument has occurred. |

The three checks track a payment, constrain entry into `Shipped` and
verify that a cancelled order stays cancelled. The F# example uses
[union cases](../tests/histories-unions/Orders.fs). The same checks
work with [F# enums](../tests/histories-fsharp/Orders.fs).

```csharp
enum Status { Pending, Paid, Shipped, Cancelled, Refunded, Invalid }
enum Command { Pay, Ship, Cancel, Refund, Retry }

static Status Apply(Status state, Command command) => (state, command) switch
{
    (Status.Pending, Command.Pay) => Status.Paid,
    (Status.Pending, Command.Cancel) => Status.Cancelled,
    (Status.Paid, Command.Ship) => Status.Shipped,
    (Status.Paid, Command.Refund) => Status.Refunded,
    (Status.Invalid, _) => Status.Shipped,
    _ => state
};

[StateMachine(nameof(Apply), nameof(Status.Pending), nameof(Command.Pay))]
static bool ShipmentRequiresPayment(Status state, bool paymentSeen) =>
    state != Status.Shipped || paymentSeen;

[StateMachine(nameof(Apply), nameof(Status.Pending))]
static bool OnlyPaidCanShip(Status before, Command command, Status after) =>
    after != Status.Shipped || before == Status.Shipped ||
    (before == Status.Paid && command == Command.Ship);

[StateMachine(nameof(Apply), nameof(Status.Cancelled))]
static bool CancelledStaysCancelled(Status state) => state == Status.Cancelled;
```

<div class="fs-alt"></div>

```fsharp
type Status = Pending | Paid | Shipped | Cancelled | Refunded
type Command = Pay | Ship | Cancel | Refund | Retry

let apply state command =
    match state with
    | Status.Pending ->
        match command with
        | Command.Pay -> Status.Paid
        | Command.Cancel -> Status.Cancelled
        | _ -> state
    | Status.Paid ->
        match command with
        | Command.Ship -> Status.Shipped
        | Command.Refund -> Status.Refunded
        | _ -> state
    | _ -> state

[<StateMachine(nameof apply, nameof Status.Pending, nameof Command.Pay)>]
let shipmentRequiresPayment (state: Status) paymentSeen =
    state <> Status.Shipped || paymentSeen

[<StateMachine(nameof apply, nameof Status.Pending)>]
let onlyPaidCanShip (before: Status) (command: Command) (after: Status) =
    after <> Status.Shipped || before = Status.Shipped ||
    (before = Status.Paid && command = Command.Ship)

[<StateMachine(nameof apply, nameof Status.Cancelled)>]
let cancelledStaysCancelled (state: Status) = state = Status.Cancelled
```

The F# repository example matches both values together with
`match state, command with`. Build it in Release. A Debug build can retain
a `System.Tuple` local that the prover skips. The nested matches above
work in both configurations.

The flag starts false and stays true once the command occurs, even when
the workflow ignores it. For example, `[Cancel, Pay]` leaves the status
`Cancelled` with `paymentSeen = true`. To check successful payment, model
an event such as `PaymentAccepted` or encode acceptance in the state.

In the [order history guide](how-to/check-order-history.md#read-the-statemachine-arguments),
`Retry` moves a cancelled order to `Paid`. The spec `onlyPaidCanShip`
passes because `Ship` starts in `Paid`. The spec `shipmentRequiresPayment`
fails on `[Cancel, Retry, Ship]` because `paymentSeen` is still false.

### Commands with payloads

A workflow might require approval by a manager. Checking for any
`Approve` command would let a clerk's approval satisfy that rule.
The [F# approval example](../tests/histories-payload/Orders.fs)
checks the role as well as the command.

```fsharp
type Status = Draft | Pending | Approved | Rejected
type Role = Clerk | Manager
type DocumentType = Invoice | Receipt
type Command = Submit of DocumentType | Approve of Role | Reject

let apply state command =
    match state, command with
    | Draft, Submit Invoice -> Pending
    | Pending, Approve Manager -> Approved
    | Pending, Reject -> Rejected
    | _ -> state

[<StateMachine(nameof apply, nameof Status.Draft, "Approve(Manager)")>]
let requiresManager (state: Status) seen = state <> Approved || seen
```

The third attribute argument selects what the flag remembers.

| Argument | Sets the flag on |
| --- | --- |
| `nameof Command.Approve` | Any `Approve`, including `Approve Clerk` |
| `"Approve(Manager)"` | Only `Approve Manager` |
| `"Allow(true)"` | Only `Allow true` for a Boolean command case |

Write the exact case and member names without spaces or type qualifiers.
Use lowercase `true` and `false`. An unknown selector skips the check.
The flag includes ignored requests. To require the right role on the
actual transition to `Approved`, also check the three-argument edge rule
`onlyManager` in the example.

If a second branch lets a clerk approve a pending invoice, the broad
approval check still passes. The role-specific check finds this history.

```text
history = [Submit(Invoice), Approve(Clerk)], state = Approved, Approve(Manager) seen = false
```

Build the example from the repository root. The spec `requiresManager`
checks `apply` and should prove. The spec `bypass` checks `broken`, which
lets a clerk approve an invoice. Expect exit code 1 for `bypass`.

```sh
dotnet build tests/histories-payload -c Release
dotnet prove tests/histories-payload/bin/Release/net10.0/Specs.dll --only requiresManager
dotnet prove tests/histories-payload/bin/Release/net10.0/Specs.dll --only bypass
```

### Guards and data-carrying states

The C# examples below use C# 15. For native `union` states and commands,
[run the prover from source](cli.md#run-from-source) with the matching
[annotations](../annotations/Prove.cs). DotNetProve 0.1.11 and earlier skip
these workflow checks. For a .NET 10 project, see the
[compiler setup](support.md#runtime-types) or use the
[record hierarchy version](../tests/histories-data-csharp/Orders.cs).

A shipping rule that only checks for a previous `Pay` accepts an attempted
payment of zero. To check acceptance, give the command an amount and a
confirmation flag. Keep the accepted amount in the state.

The [C#](../tests/histories-data-csharp/Unions.cs) and
[F#](../tests/histories-data-fsharp/Orders.fs) examples check two rules.
First, both `Paid` and `Shipped` must carry a positive amount. Second, a
pending order must accept exactly the confirmed positive payments and
store the submitted amount. Without the second rule, a transition that
ignores every payment would pass.

```csharp
union Status(Pending, Paid, Shipped);
sealed record Pending;
sealed record Paid(int Amount);
sealed record Shipped(int Amount);

union Command(Pay, Ship);
sealed record Pay(int Amount, bool Confirmed);
sealed record Ship;

static Status Initial() => new Pending();

static Status Apply(Status state, Command command) => (state, command) switch
{
    (Pending, Pay p) when p.Confirmed && p.Amount > 0 => new Paid(p.Amount),
    (Paid p, Ship) => new Shipped(p.Amount),
    _ => state
};

[StateMachine(nameof(Apply), nameof(Initial))]
static bool UnionPositiveAmount(Status state) => state switch
{
    Paid p => p.Amount > 0,
    Shipped s => s.Amount > 0,
    Pending => true,
    null => false
};

[StateMachine(nameof(Apply), nameof(Initial))]
static bool UnionPaymentGuard(Status before, Command command, Status after) =>
    before is not Pending || command is not Pay p ||
    (p.Confirmed && p.Amount > 0 ? after is Paid paid && paid.Amount == p.Amount : after is Pending);
```

<div class="fs-alt"></div>

```fsharp
type Status = Pending | Paid of amount:int | Shipped of amount:int | Cancelled
type Command = Pay of amount:int * confirmed:bool | Ship | Cancel | Retry

let apply state command =
    match state, command with
    | Pending, Pay (amount, true) when amount > 0 -> Paid amount
    | Pending, Cancel -> Cancelled
    | Paid amount, Ship -> Shipped amount
    | _ -> state

[<StateMachine(nameof apply, nameof Status.Pending)>]
let positiveAmount state =
    match state with
    | Paid amount | Shipped amount -> amount > 0
    | _ -> true

[<StateMachine(nameof apply, nameof Status.Pending)>]
let acceptsExactlyConfirmedPositivePayments before command after =
    match before, command, after with
    | Pending, Pay (amount, confirmed), Paid stored ->
        confirmed && amount > 0 && stored = amount
    | Pending, Pay (amount, confirmed), Pending ->
        not confirmed || amount <= 0
    | Pending, Pay _, _ -> false
    | _ -> true
```

The invariant covers `Paid` because that is where `Ship` gets its amount.
The guard covers every signed `int`, including negative amounts and zero.

In C#, `union` lists the cases directly. Use a pure static initializer
to create the starting state. To observe every payment attempt, pass
`nameof(Pay)` as the third argument to `StateMachine`.

A C# union can also be empty. The transition leaves the order unchanged
on `default(Command)`. The `null` arm of `UnionPositiveAmount` rules out
`default(Status)` both initially and after every command. A boxed struct
case such as `Credit(0)` still counts as a credit.

F# transitions can use complete active patterns. A non-null `Choice`
can also be the state or command type. Give a choice state a pure
initializer and use an outer case name such as `"Choice1Of2"` to observe
a command. The prover tracks the outer case across histories and checks
the rule for arbitrary payloads, including nested choices and immutable
records. An observed case alone says nothing about acceptance.

The [choice workflows](../tests/histories-data-fsharp/Choices.fs) check
that a payment is positive and that the transition retains the submitted
record. Another workflow fails when the same command object is submitted
twice. The history identifies which command was reused. Mutable record
payloads and choices stored in fields of another union or record remain
unresolved in these workflows.

Both shipping test projects include a faulty variant with `>= 0`. The prover finds
`history = [Pay(0, true), Ship], state = Shipped(0)`. The last check in
each pair deliberately exits with code 1.

```sh
dotnet build tests/histories-data-fsharp -c Release
dotnet prove tests/histories-data-fsharp/bin/Release/net10.0/Specs.dll --only positiveAmount
dotnet prove tests/histories-data-fsharp/bin/Release/net10.0/Specs.dll --only zeroShipment
dotnet build tests/histories-data-csharp -c Release
dotnet run -c Release --project src/DotNetProve -- tests/histories-data-csharp/bin/Release/net10.0/Specs.dll --only UnionPaymentGuard
dotnet run -c Release --project src/DotNetProve -- tests/histories-data-csharp/bin/Release/net10.0/Specs.dll --only UnionZeroShipment
```

Use a fieldless F# case as the seed or supply a pure, parameterless
initializer such as `let initial () = Paid 42`. Give the initializer a
name distinct from every state case or enum member. The attribute stores
only the name, so an ambiguous seed leaves the check `skipped`.
Reference-type states and commands are non-null. Fields use the prover's
[ordinary data model](support.md).
Examples include multiple fields, integers, decimals, strings, nested
reference unions, immutable records and options. Use explicit pattern
matches for complex values. The operations used in a guard must also be
supported. Open hierarchies, array fields, overlapping state and command
object types and exhausted object pools can leave the proof unresolved.

For these workflows the checker uses induction. It checks the initial
state, then considers arbitrary field values within each reachable case
and observed flag combination. A state predicate must hold initially and
be preserved by every step. An edge predicate must hold for every step
from the covered cases. The checker also verifies that all successors
stay within the cover. A proof covers **all finite histories**.

### Automatic bounds for workflow states

Use C# 15 `closed record` when the cases share a base type. Seal each
case to close the hierarchy. Here `Status` and `Command` are reference
types, so the workflow checks only their non-null instances.

A case can include values that no command produces. Only a positive
`Save` can create a `Stored` state. Can the checker rule out a stored
value of −1 before any command, without an explicit invariant?

```csharp
closed record Status;
sealed record Empty : Status;
sealed record Stored(int Value) : Status;
sealed record Released : Status;

closed record Command;
sealed record Save(int Value) : Command;
sealed record Release(int Key) : Command;
sealed record Retry : Command;

static Status Initial() => new Empty();

static Status Apply(Status state, Command command) => (state, command) switch
{
    (Empty, Save s) when s.Value > 0 => new Stored(s.Value),
    (Stored s, Release r) when s.Value == r.Key => new Released(),
    _ => state
};

[StateMachine(nameof(Apply), nameof(Initial))]
static bool WithoutInvariant(Status before, Command command, Status after) =>
    before is not Stored { Value: -1 };
```

<div class="fs-alt"></div>

```fsharp
type Status = Empty | Stored of int | Released
type Command = Save of int | Release of int | Retry

let apply state command =
    match state, command with
    | Empty, Save value when value > 0 -> Stored value
    | Stored value, Release key when value = key -> Released
    | _ -> state

[<StateMachine(nameof apply, nameof Status.Empty)>]
let withoutInvariant before (_: Command) (_: Status) =
    match before with
    | Stored -1 -> false
    | _ -> true
```

The checker infers and proves `Stored.Value > 0` in C# and
`Stored.item > 0` in the [F# storage workflow](../tests/histories-data-fsharp/Orders.fs).
It still considers attempts to save −1 and zero. In the C# shipping example,
`InferredPayment` checks only shipments. The prover derives
`Paid.Amount > 0` to show that shipping copies a positive amount.

### Comparing fields and nested payloads

A withdrawal may have a different limit on every command. A fixed upper
bound cannot express the rule that each approved payment fits **its own
limit**. Store the payment and its limit together in the approved state.
The [C# example](../tests/histories-data-csharp/Orders.cs) creates a
payment when approving the command. The [F# example](../tests/histories-data-fsharp/Orders.fs)
takes the payment record directly from the command.

```csharp
closed record State;
sealed record Empty : State;
sealed record Payment(int Amount);
sealed record Approved(Payment Payment, long Limit) : State;

closed record Command;
sealed record Approve(int Amount, long Limit) : Command;
sealed record Reset : Command;

static State Initial() => new Empty();

static State Apply(State state, Command command) => command switch
{
    Approve a when a.Amount > 0 && a.Amount <= a.Limit =>
        new Approved(new Payment(a.Amount), a.Limit),
    Reset => new Empty(),
    _ => state
};

[StateMachine(nameof(Apply), nameof(Initial))]
static bool ApprovedWithinLimit(State before, Command command, State after) =>
    before is not Approved a || a.Payment is { Amount: > 0 } && a.Payment.Amount <= a.Limit;
```

<div class="fs-alt"></div>

```fsharp
type Payment = { Amount: int }
type Status = Empty | Approved of payment:Payment * limit:int64
type Command = Approve of Payment * int64 | Reset

let apply state command =
    match command with
    | Approve (payment, limit) when payment.Amount > 0 && int64 payment.Amount <= limit ->
        Approved (payment, limit)
    | Reset -> Empty
    | _ -> state

[<StateMachine(nameof apply, nameof Status.Empty)>]
let approvedWithinLimit before (_: Command) (_: Status) =
    match before with
    | Approved (payment, limit) -> payment.Amount > 0 && int64 payment.Amount <= limit
    | _ -> true
```

The rule checks the state **before** the next command. The prover has to
show that the earlier approval established a positive amount within the
stored limit. The linked F# tests also prove `Held.amount <= Held.balance` for
the separate `heldWithinBalance` rule.

In C#, the prover checks `Approved.Payment != null` separately. When a transition
can store null, `OptionalPayment` proves only `Approved.Payment.Amount > 0
when Approved.Payment != null`. The stronger `MissingPayment` rule fails on
`[Approve(0, 10), Reset]`. The faulty `OverLimit` transition accepts an
amount of 11 against a limit of 10. Its history is `[Approve(11, 10), Reset]`.

When the first induction fails, the checker tries integer bounds against
zero, constants from the transition and other fields of the same state
case. It compares signed and unsigned values at a common width that
preserves both values. It follows up to three nested object references,
considers up to 24 fields per case and tries up to eight thresholds and
96 candidate facts. These limits affect inference. A successful proof
still covers all allowed values and all finite histories.

The checker rejects candidates that fail initially or after a step and
rechecks the remaining facts together. Only a conjunction proved
independently of the requested property and its helpers can strengthen
the induction. The report omits extra facts when it can recheck a
smaller set. Write an explicit `[StateMachine]` spec for these checks.
Automatic [workflow discovery](specs.md#discovering-business-invariants)
still requires a finite graph.

### Identity, retries and balances

Two rules that sound similar can fail independently. An owner and an
approver must be different people. A retry must also keep the original
owner. Swapping the two people satisfies the first rule and breaks the
second. These specs check both rules along with the transaction ID.

```csharp
closed record State;
sealed record Empty : State;
sealed record Active(ulong OwnerId, ulong ApproverId, ulong TransactionId, ulong ReceiptId) : State;
closed record Command;
sealed record Start(ulong OwnerId, ulong ApproverId, ulong TransactionId) : Command;
sealed record Retry : Command;
static State Initial() => new Empty();
static State Apply(State state, Command command) => (state, command) switch
{
    (Empty, Start s) when s.OwnerId != s.ApproverId =>
        new Active(s.OwnerId, s.ApproverId, s.TransactionId, s.TransactionId),
    (Active a, Retry) => new Active(a.OwnerId, a.ApproverId, a.ReceiptId, a.TransactionId),
    _ => state
};

[StateMachine(nameof(Apply), nameof(Initial))]
static bool KeepsIdentity(State before, Command command, State after) =>
    before is not Active a || after is Active b && a.OwnerId == b.OwnerId &&
    a.TransactionId == b.TransactionId && b.OwnerId != b.ApproverId;
```

<div class="fs-alt"></div>

```fsharp
type State =
    | Empty
    | Active of ownerId:uint64 * approverId:uint64 * transactionId:uint64 * receiptId:uint64
type Command = Start of uint64 * uint64 * uint64 | Retry

let apply state command =
    match state, command with
    | Empty, Start (owner, approver, id) when owner <> approver ->
        Active (owner, approver, id, id)
    | Active (owner, approver, id, receipt), Retry ->
        Active (owner, approver, receipt, id)
    | _ -> state

[<StateMachine(nameof apply, nameof State.Empty)>]
let keepsIdentity before (_: Command) after =
    match before, after with
    | Empty, _ -> true
    | Active (owner, _, id, _), Active (next, approver, nextId, _) ->
        owner = next && id = nextId && next <> approver
    | _ -> false
```

On a retry the transition reconstructs the transaction ID from the receipt.
In the [C# account workflow](../tests/histories-data-csharp/Orders.cs),
the checker infers and proves `Active.TransactionId = Active.ReceiptId` and
`Active.OwnerId != Active.ApproverId`. On the faulty transition,
`StillDistinct` proves, but `ReplacedOwner` fails after
`[Start(1, 2, 3), Retry]`.

The equality and inequality checks include integer values, Booleans,
CLR enums of the same type, fieldless F# unions with one singleton per
case and standard equality, strings and framework GUIDs. String comparisons
use ordinal contents and account for nulls. GUID comparisons use all 128
bits. The [F# payment workflow](../tests/histories-data-fsharp/Orders.fs)
checks the order ID, code and currency against the nested payment record.
This support covers value comparisons. Other operations such as generating
a fresh GUID can still leave a proof unresolved.

To see which values survive an update, run the CLI with `--infer` on a
proved data-carrying workflow. It checks the same field path on the
successor whenever the predecessor has that field. Dropping the field
also breaks preservation. It first tries every command together, then
individual named commands for the remaining fields. For example,
`sameOrder` reports that `Retry` preserves `Paid.orderId`. A new `Pay` can
replace the order. The analysis considers up to 24 source fields and
eight named commands for individual checks. A missing result leaves
preservation open. Write an explicit edge rule for required guarantees.

```sh
dotnet build tests/histories-data-fsharp -c Release
dotnet build tests/histories-data-csharp -c Release
dotnet prove tests/histories-data-fsharp/bin/Release/net10.0/Specs.dll --only sameOrder --infer --widths 32,64
dotnet prove tests/histories-data-csharp/bin/Release/net10.0/Specs.dll --only KeepsIdentity --infer --widths 32,64
dotnet prove tests/histories-data-csharp/bin/Release/net10.0/Specs.dll --only ReplacedOwner --widths 32,64
```

For balances, the checker tries equations of the form `total = paid + remaining`
on three distinct integer fields in the same case. This also expresses
`remaining = total - paid`. It widens the values before adding them so
a wrapped result cannot establish the mathematical equation. The code
under test retains its own .NET arithmetic semantics. Widen the operands
in the spec too when checking a mathematical total.

```csharp
closed record State;
sealed record Open : State;
sealed record Partial(int Total, int Paid, int Remaining) : State;
closed record Command;
sealed record Charge(int Total, int Paid) : Command;
sealed record Retry : Command;
static State Initial() => new Open();
static State Apply(State state, Command command) => command switch
{
    Charge c when c.Paid >= 0 && c.Paid <= c.Total => new Partial(c.Total, c.Paid, c.Total - c.Paid),
    _ => state
};

[StateMachine(nameof(Apply), nameof(Initial))]
static bool Balanced(State before, Command command, State after) =>
    before is not Partial p || (long)p.Paid + p.Remaining == p.Total;
```

<div class="fs-alt"></div>

```fsharp
type State = Open | Partial of total:int * paid:int * remaining:int
type Command = Charge of int * int | Retry

let apply state command =
    match command with
    | Charge (total, paid) when paid >= 0 && paid <= total ->
        Partial (total, paid, total - paid)
    | _ -> state

[<StateMachine(nameof apply, nameof State.Open)>]
let balanced before (_: Command) (_: State) =
    match before with
    | Partial (total, paid, remaining) -> int64 remaining = int64 total - int64 paid
    | _ -> true
```

In the F# example, `wrongChange` fails after `[Charge(10, 4), Retry]`
because the stored remainder is 7. In the C# example, `Wrapped` fails
when subtracting 1 from `int.MinValue` produces `int.MaxValue`.

### Constructor guarantees and command histories

The [C# construction examples](../tests/histories-data-csharp/Orders.cs)
include a sealed record whose constructor stores `x < 1 ? 1 : x` in a
get-only `Value`. The `Positive` rule proves for every finite history,
including when the caller supplies zero or a negative number.

For sealed records with readonly scalar fields, induction can use the
values produced by all supported constructors, including private ones.
The prover checks that the object cannot escape during initialization.
It treats a copy as preserving the original values only after checking
that the compiled code copies every field unchanged. An alternate
constructor that stores zero defeats the guarantee. An `init` setter can
also replace a value after construction.

Read the arguments in a history as stored field values. For example,
the `InitBypass` witness `Editable(0)` can be replayed with
`new Editable(1) { Value = 0 }`. The search must find a way to construct
the command with those values. It cannot use a restriction on the
search as an assumption in the proof. A custom copy constructor or
private factory can leave a check `skipped` if the search cannot
validate how to construct the command.

For a struct payload, `default(T)` is possible even if every constructor
sets a field to a positive value. The history search also checks the
values produced by supported struct constructors. If induction admits a
negative value but the search cannot construct it, the rule stays open.
For an F# option, Result or Choice, only the active case supplies a payload.
The [Choice construction example](../tests/histories-data-fsharp/Choices.fs)
wraps a struct inside a payment record. Its constructor stores `1` even
when called with `9`, and the default struct stores `0`. The search can
report either stored value. The rule excluding `9` stays open when
induction admits it and the search finds no way to construct it.

For a computed string stored in a field, the prover preserves up to 64
UTF-16 code units when the length is constant. For a symbolic length it
must prove that the store path limits the value to 16 code units.
A longer or unbounded result leaves the check `skipped`.

A retry can submit the same object twice. When the history says
`command 2 reuses command 1`, replay it with the original instance.
Nested command objects have identity labels. In
`Cmd(Child(1)#1, Child(1)#1)`, pass the same child twice. In
`Cmd(Child(1)#1, Child(1)#2)`, create two children with equal values. If a
transition throws, `prior state` identifies the state before that command.
There is no successor to replay.

### Strengthening a workflow with a checked invariant

If induction still fails, the checker searches from the initial state
through six commands. A real failure includes a command history. If the
search finds none, the result stays `skipped`. A **hypothetical predecessor**
shows where induction got stuck. Its reachability remains open.

The [search depth example](../tests/histories-data-fsharp/Orders.fs)
illustrates why this matters. Starting at `Count 0`, six advances and
one `Finish` reach `Failed`. The prover reports `Count(6)` as hypothetical.
Starting at `Count 1`, it can show the full six-command failure.

Now suppose the storage workflow accepts only even values. The
[F# rule `needsParity`](../tests/histories-data-fsharp/Orders.fs) reports
`hypothetical predecessor Stored(3)` because integer bounds cannot express
parity. Supply a Boolean helper that checks whether the stored value is even.

```csharp
closed record Status;
sealed record Empty : Status;
sealed record Stored(int Value) : Status;
sealed record Released : Status;

closed record Command;
sealed record Save(int Value) : Command;
sealed record Release(int Key) : Command;
sealed record Retry : Command;

static Status Initial() => new Empty();

static Status SaveEven(Status state, Command command) =>
    command is Save s && s.Value % 2 == 0 ? new Stored(s.Value) : state;

static bool IsEven(Status state) => state is not Stored s || s.Value % 2 == 0;

[StateMachine(nameof(SaveEven), nameof(Initial))]
[Invariant(nameof(IsEven))]
static bool CheckedParity(Status before, Command command, Status after) =>
    before is not Stored { Value: 3 };
```

<div class="fs-alt"></div>

```fsharp
type Status = Empty | Stored of int | Released
type Command = Save of int | Release of int | Retry

let saveEven state command =
    match command with
    | Save value when value % 2 = 0 -> Stored value
    | _ -> state

let isEven = function Stored value -> value % 2 = 0 | _ -> true

[<StateMachine(nameof saveEven, nameof Status.Empty); Invariant(nameof isEven)>]
let checkedParity before (_: Command) (_: Status) =
    match before with
    | Stored 3 -> false
    | _ -> true
```

The checker proves that the helper accepts the empty state and verifies
that every command preserves the invariant. That rules out a stored
value of 3 for every finite history.

A helper also works with state predicates and observed commands. In the
[C# shipping example](../tests/histories-data-csharp/Orders.cs), the helper
states a fact about `Paid` that the shipping rule needs.

```csharp
static bool ValidPayment(Status state) => state is not Paid p || p.Amount > 0;

[StateMachine(nameof(Apply), nameof(Initial))]
[Invariant(nameof(ValidPayment))]
static bool ShipsPositiveAmount(Status state) => state is not Shipped s || s.Amount > 0;
```

Repeat the attribute to supply several helpers. The checker proves them
together with the state predicate. For finite graphs, it checks each
helper at every reachable state, including the initial state. A false
helper fails the annotated check and the diagnostic names the helper.
An unresolved helper leaves the proof open. Missing methods, invalid
signatures, contract blocks and `Prove.Assume` cannot establish a helper.

Build the examples from the repository root. The C# spec `InvalidPayment`
checks a faulty transition that accepts a payment of zero. DotNetProve reports
`[Invariant] 'ValidPayment' fails` after `Pay(0, true)`.

```sh
dotnet build tests/histories-data-fsharp -c Release
dotnet build tests/histories-data-csharp -c Release
dotnet prove tests/histories-data-fsharp/bin/Release/net10.0/Specs.dll --only withoutInvariant
dotnet prove tests/histories-data-fsharp/bin/Release/net10.0/Specs.dll --only checkedParity
dotnet prove tests/histories-data-csharp/bin/Release/net10.0/Specs.dll --only InferredPayment
dotnet prove tests/histories-data-csharp/bin/Release/net10.0/Specs.dll --only ShipsPositiveAmount
dotnet prove tests/histories-data-csharp/bin/Release/net10.0/Specs.dll --only InvalidPayment
```

### Record states

Can the person who submitted a request approve it? The answer depends
on the requester stored by an earlier step. The [F# request workflow](../tests/histories-records/Orders.fs)
keeps both people, the status and a signature flag in one record.

```fsharp
type Person = Alice | Bob
type Status = Draft | Pending | Approved
type Request = { Status: Status; Requester: Person; Approver: Person; Signed: bool }
type Command = Submit of Person | Approve of Person | Reset

let initial () =
    { Status = Draft; Requester = Alice; Approver = Alice; Signed = false }

let apply state command =
    match state.Status, command with
    | Draft, Submit who -> { state with Status = Pending; Requester = who }
    | Pending, Approve who when who <> state.Requester ->
        { state with Status = Approved; Approver = who; Signed = true }
    | _, Reset -> initial ()
    | _ -> state

[<StateMachine(nameof apply, nameof initial)>]
let separation (state: Request) =
    state.Status <> Approved || state.Requester <> state.Approver
```

The initial names are placeholders. The requester becomes meaningful
on submission and the approver on approval. This example proves the rule
for the two declared people and every finite history of their commands.
Use the actual domain when checking a production policy.

For a record, the second attribute argument names a pure, parameterless
function in the same module. The checker verifies that the function
returns one valid starting record. In this example each distinct combination
of field values counts toward the reachable state limit. Two pending requests
with different requesters can have different successors. Returning an
unchanged record or allocating a copy with identical fields reaches the
same combination. A transition spec can inspect the actual before and
after objects.

For graph exploration use an immutable F# reference record with Boolean,
[uint64 identity](#symbolic-identities), CLR enum or fieldless F# reference
union fields. Other supported fields use [induction](#guards-and-data-carrying-states).
Mutable fields, struct records and type invariants on the state are unsupported. A null record or a null
union field fails the check.

```sh
dotnet build tests/histories-records -c Release
dotnet prove tests/histories-records/bin/Release/net10.0/Specs.dll --only separation
dotnet prove tests/histories-records/bin/Release/net10.0/Specs.dll --only selfApproval
```

The spec `selfApproval` checks `broken`, which lets Alice approve her own
request. DotNetProve reports the following counterexample and exits with code 1.

```text
history = [Submit(Alice), Approve(Alice)], state = { Status = Approved, Requester = Alice, Approver = Alice, Signed = true }
```

### Symbolic identities

An expense can be submitted by any user. Even after a rejection and
reopening, the original requester must not approve it. Use `uint64` or
an F# type abbreviation such as `UserId` for record fields and command
payloads. Each command can carry any of the 2⁶⁴ possible values, including
zero and `UInt64.MaxValue`. Each step can reuse an earlier ID or introduce
a new one.

```fsharp
type UserId = uint64
type Status = Draft | Pending | Rejected | Approved
type Expense = { Status: Status; Requester: UserId; Approver: UserId }
type Command = Submit of UserId | Reject of UserId | Reopen of UserId | Approve of UserId

let initial () = { Status = Draft; Requester = 0UL; Approver = 0UL }

let apply state command =
    match state.Status, command with
    | Draft, Submit who -> { state with Status = Pending; Requester = who }
    | Pending, Reject who when who <> state.Requester -> { state with Status = Rejected }
    | Rejected, Reopen _ -> { state with Status = Pending }
    | Pending, Approve who when who <> state.Requester ->
        { state with Status = Approved; Approver = who }
    | _ -> state

[<StateMachine(nameof apply, nameof initial)>]
let separation (state: Expense) =
    state.Status <> Approved || state.Requester <> state.Approver

[<StateMachine(nameof apply, nameof initial)>]
let preservesRequester (before: Expense) (cmd: Command) (after: Expense) =
    before.Status = Draft || before.Requester = after.Requester
```

The spec `separation` compares the requester and approver IDs stored on
an approved expense. If reopening replaced the requester ID, the original
requester could approve the expense and still pass that check.
`preservesRequester` checks that the ID stays fixed after submission.
Zero in the draft is a placeholder and remains a legal user ID.

The [expense example](../tests/histories-identities/Orders.fs) includes
the function `broken`, which checks the approver against the person who
reopened the expense. Run `separation` and `preservesRequester` on `apply`.
Then run `selfApproval` to see where `broken` allows self-approval.

```sh
dotnet build tests/histories-identities -c Release
dotnet prove tests/histories-identities/bin/Release/net10.0/Specs.dll --only separation
dotnet prove tests/histories-identities/bin/Release/net10.0/Specs.dll --only preservesRequester
dotnet prove tests/histories-identities/bin/Release/net10.0/Specs.dll --only selfApproval
```

```text
history = [Submit(UserA), Reject(UserB), Reopen(UserC), Approve(UserA)]
```

#### Comparing identities

A label has the same numeric ID throughout one report. The report includes
the actual IDs so you can run the commands again. The [test replay](../tests/histories-identities/Replay.fsx)
does this against both implementations.

The checker groups records by their other field values and which ID fields
are equal. It keeps a concrete history for each group. Before returning a
proof, it asks Z3 whether **any** record in those groups can violate a check
or reach an uncovered successor. Discovery also checks that all transitions
are covered for each source group and command category. If a value such as a
special account number matters, the checker can distinguish additional IDs
and repeat the search. A possible failure in an unreachable record never
counts as a counterexample.

The 256-node limit counts groups including the history flag. If four
refinements are insufficient, or Z3 cannot finish, the proof stays unresolved
and discovery withholds the workflow facts. Use the command case name to
track any `Approve` and compare IDs in a predicate to check who acted.
Exact numeric ID selectors, `Guid` fields and single-case wrappers around
`uint64` are outside this model.

### Retries and persisted events

A document receives a second completion command after it is published.
Returning the previous result and requesting a second journal write can both
leave the phase at `Published`. A terminal-state check passes in both cases.
The seen-command flag also records attempts that the aggregate rejected.

To detect the extra write, the [FCQRS experiment](../experiments/fcqrs/README.md)
records the decision on **each** step in `after.WroteCompletion`. It sets the
flag to true only for a request to persist a completion, clearing it on every
other outcome. A transition rule then requires the **previous** phase to be
waiting whenever the flag is true. The rule catches the second completion.
Checking that the slug matches needs a separate rule.

This uses an ordinary record state and an explicit observation. The experiment
extracts a finite table by running the sample on selected inputs. A proof of
that table covers every finite history over those commands. It leaves other
inputs and the behavior of the actual journal open.

### How history checks work

The prover starts with the initial state and an empty history. It uses
induction for [richer data](#guards-and-data-carrying-states) and when a
pure initializer returns an enum or a fieldless union. Naming an enum
member or a fieldless case directly keeps the graph algorithm for finite
commands. The finite record model also uses that algorithm with a pure
initializer.

For each reachable state and flag combination, the graph algorithm checks
the property and transition safety for every command. Enum commands
include every bit pattern, even unnamed values. Union commands range over all declared cases. Each case
can have one Boolean, `uint64`, CLR enum or fieldless F# reference union payload.
Each step can use a different value, even when repeating the same case.
Enum payloads include unnamed values as well.
A union transition must return a declared state case. Returning
`Unchecked.defaultof<Status>` (null) fails the check.

The prover asks Z3 for commands leading to new combinations and visits them in
breadth-first order. Once no new combination is reachable, the visited
set is closed under every step. This proves safety for all finite histories,
including cycles and retries. It does not establish that an order eventually
ships.

The checker skips exploration beyond 256 distinct state and flag combinations.
This limits the size of the reachable set. There is no command-count bound.
A timeout or undecided query also leaves the proof open. Put the complete
workflow state in the enum value, union case or record. Struct unions are unsupported. Keep data that affects later decisions in
the model. Removing it can change the property being checked.
Mutable static inputs, contract summaries,
quantifiers, loop summaries, explicit bounds and `Prove.Assume` are unsupported.
Use inline helpers and handle unexpected commands in the transition itself.
The CLI prints a failing history. Automatic `--replay` of histories is unsupported.

### Proving a fold over an array of commands

Can an order ship without a payment? Start with a pure function that takes
the current status and one command. The [C# example](../tests/csharp/OrderStates.cs)
and [F# example](../tests/fsharp/OrderStates.fs) use these rules.

| Current status | Command | Next status |
| --- | --- | --- |
| Pending | Pay | Paid |
| Pending | Cancel | Cancelled |
| Paid | Ship | Shipped |
| Paid | Refund | Refunded |

Every other combination leaves the status unchanged. A single call can
establish that only a paid order can enter `Shipped`. To check a whole
history, fold the same function over the commands. For instance, can any
sequence of commands revive a cancelled order?

```csharp
[Prove]
static bool CancelledStaysCancelled(Command[] commands)
{
    return commands.Aggregate(Status.Cancelled, Apply) == Status.Cancelled;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the transition and enums in tests/fsharp/OrderStates.fs"
[<Prove>]
let cancelledStaysCancelled (commands: Command[]) =
    Array.fold apply Status.Cancelled commands = Status.Cancelled
```

Both proofs cover arbitrary lengths, including an empty history. The list
examples use `All` or `List.forall` to exclude `Pay` from the input. Starting
at `Pending`, the only possible final states are then `Pending` and
`Cancelled`.

To check the payment rule **without restricting the input**, carry a flag
alongside the status. Start with `PaymentSeen` false and set it on every
`Pay` command.

```csharp
public readonly record struct History(Status State, bool PaymentSeen);

[Prove]
static bool ShipmentRequiresPayment(Command[] commands)
{
    var result = commands.Aggregate(new History(Status.Pending, false), (h, c) =>
        new History(Apply(h.State, c), h.PaymentSeen || c == Command.Pay));
    return result.State != Status.Shipped || result.PaymentSeen;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the transition and enums in tests/fsharp/OrderStates.fs"
type History = { State: Status; PaymentSeen: bool }

[<Prove>]
let shipmentRequiresPayment (commands: Command[]) =
    let result =
        commands |> Array.fold (fun h c ->
            { State = apply h.State c; PaymentSeen = h.PaymentSeen || c = Command.Pay }
        ) { State = Status.Pending; PaymentSeen = false }
    result.State <> Status.Shipped || result.PaymentSeen
```

The prover checks which state and flag combinations can be ruled out at
the seed and after each step. Here both `Paid` and `Shipped` require
`PaymentSeen`. If the update forgets to set the flag, the proof becomes
inconclusive. The rule gives no guarantee that an order eventually ships.
For example, `[Pay, Ship]` ends at `Shipped` while `[Ship, Pay]` ends at `Paid`.

Use CLR enums in both languages and a read-only folder. The transition
can be a static function of two enums returning the state enum. The
prover considers the declared values as candidates and checks each
invariant by induction. An unnamed value such as `(Status)99` can still
be a seed or a result. If the surviving invariants are too weak, the
prover reports an inconclusive fold. A short concrete history can give
a replayable counterexample.

## Loop invariants and termination

For optimized C# [dictionary searches](#dictionary-lookups-in-a-loop),
[backward merges and sorted array compaction](#merging-and-compacting-sorted-arrays),
try the ordinary implementation first. The prover can infer and check
invariants and a decreasing measure for these patterns.

To supply your own, put one or more `Prove.Invariant` calls followed by
`Prove.Decreases` first in a `while` or `for` body in C# or F#.
This loop clears every element for any
array length. The prover uses induction to check it.

```csharp
public static void ClearLoop(int[] a)
{
    Contract.Ensures(Contract.ForAll(0, a.Length, k => a[k] == 0));
    for (int i = 0; i < a.Length; i++)
    {
        Prove.Invariant(0 <= i && i <= a.Length);
        Prove.Invariant(Contract.ForAll(0, i, k => a[k] == 0));
        Prove.Decreases((long)a.Length - i);
        a[i] = 0;
    }
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

let clearLoop (a: int[]) =
    Contract.Ensures(Contract.ForAll(0, a.Length, fun k -> a.[k] = 0))
    let mutable i = 0
    while i < a.Length do
        Prove.Invariant(0 <= i && i <= a.Length)
        Prove.Invariant(Contract.ForAll(0, i, fun k -> a.[k] = 0))
        Prove.Decreases(int64 a.Length - int64 i)
        a.[i] <- 0
        i <- i + 1
```

Here the invariants describe the state **before the condition is tested**, even for an
empty array. The first one includes `i == a.Length` because that is how the loop
exits. The second says the prefix already visited is zero.

### F# loop annotations

F# also supports inclusive integer ranges with `to` and `downto`. This example
counts the iterations, including the case where `n` is zero.

```fsharp
[<Prove>]
let countDown (n: int) =
    Prove.Assume(n >= 0)
    let mutable total = 0
    for i = n downto 1 do
        Prove.Invariant(1 <= i && i <= n && total = n - i)
        Prove.Decreases(int64 i)
        total <- total + 1
    total = n
```

When F# emits a separate empty-range check and a final equality test, the
invariants apply at each body entry. An empty range skips the body. The last
iteration can exit even if the index wraps at an integer limit. Optimized
ranges such as `for i in 0 .. a.Length - 1 do` can instead use the same
pre-test form as the C# example, so include the exit index in the invariant.

### What must hold after one iteration?

The prover checks the invariants on entry, then considers an arbitrary loop
head satisfying them. When the condition holds, the signed 64-bit measure
must be nonnegative. Every path back to the test, including `continue`, must
preserve the invariants and strictly decrease the measure. A false condition,
`break` or `return` carries its own facts to the code that follows.

### Shared references in loops

A reference chosen before the loop keeps its identity across iterations
when the method leaves its binding alone. A reference chosen **inside**
the body can be a fresh choice on every iteration. In the
[F#](../tests/immutability-fsharp/Bindings.fs) and
[C#](../tests/immutability/Frames.cs) examples, the loop selects a ledger
by the parity of the index and checks a write through the selected alias.
The prover looks for one store to the local in the compiled body. Every
read must follow that store on every path in the iteration. Taking the
local's address or reading it after the loop prevents this inference.
Reassigning a reference and carrying it into the next iteration remains
unsupported.

Assigned scalar locals and arguments up to 64 bits get fresh values.
For a loop with no inner loop, the prover can often infer which object
fields may change, including writes through direct helpers. In
[`repeatCredit`](../tests/immutability-fsharp/Effects.fs), a single
`let` selects an account before the loop. Each iteration calls
`applyCredit`. The selected account keeps its tag, and a distinct
unchosen account keeps its balance. An inactive customer also leaves
the selected balance unchanged because the loop never changes
`customer.Active`. The only explicit invariant bounds the loop counter.

### Conditional writes

A condition can rule out a write across iterations only if it stays
valid. In `repeatActivation`, the first iteration activates the customer
and the second changes the balance. Even a write through a different
parameter can change a guard if both refer to the same object. See
[`LoopGuardAlias`](../tests/immutability/Effects.cs).

When the prover cannot account for all writes, it forgets writable
memory at the loop head. This can happen with an unknown receiver,
an address taken in the method, or a nested loop. For arrays, use
[`Prove.Modifies`](#array-frame-conditions) to limit the writable range.
State facts about the writable part as invariants. A failure marked
`under invariant` can describe an unreachable state allowed by a weak invariant.
When a report says `memory (under invariant)`, the array or object contents
shown are the original inputs. The loop may see different contents allowed
by its invariants. Compare `WeakInvariant` and `Lockstep` in [C#](../tests/csharp/Loops.cs). The
[F# tests](../tests/fsharp/Loops.fs) include the same array proof with a mutable index.

### Dictionary lookups in a loop

In [Two Sum](../tests/csharp/TwoSum.cs), `FindsPair` supplies two indices
whose values add up to the target. The search receives only the array and
target. Its entire loop is ordinary C#.

```csharp
var seen = new Dictionary<int, int>();
for (int j = 0; j < nums.Length; j++)
{
    if (seen.TryGetValue(target - nums[j], out int i))
        return new[] { i, j };
    seen[nums[j]] = j;
}
```

The prover infers bounds on `j` and `seen.Count`, and checks that
`nums.Length - j` decreases. It also checks three facts about the search.

- Every value already visited is in the dictionary.
- No two distinct positions already visited form a pair. A value can be
  its own complement, so seeing the first `3` with target `6` is legal.
- For any remaining position, a successful lookup gives an earlier
  position with the right value.

The prover checks these facts on entry and after a step from an arbitrary
state satisfying them. It still checks the actual return expression against
the spec. Changing the return to `new[] { j, j }` fails. For example,
`[2, 7, 11, 15]` with target `9` would give `[1, 1]` instead of `[0, 1]`.

This inference recognizes optimized C# loops that scan an `int[]` parameter
from zero to its length in unit steps, recording `seen[nums[j]] = j` in an
initially empty local `Dictionary<int, int>`. The optional `TryGetValue` must
return on a hit before the store. Its key can be `nums[j]`, `target - nums[j]`
or `target ^ nums[j]`, with an `int` parameter for `target`. Other forms
can fall back to ordinary execution. Explicit loop annotations in the
method take precedence.

For a scan that only records positions, the prover checks that the loop
writes only to the dictionary. If all input values are equal, it can then
prove that `Count` is zero before the first store and one thereafter.
For other inputs the inferred bounds can allow counts that no execution
produces. When a possible failure depends on an inferred dictionary state,
the prover tries a short execution from loop entry. If it cannot confirm
the failure, the check stays inconclusive. Small arrays of known length
that fit the execution budget keep their exact keys and counts.

The spec uses `Prove.Modifies(nums, 0, 0)` to protect the input array.
The dictionary is allocated after entry, so the method may update it.
See [dictionary operations](support.md#dictionaries-maps-and-sets) for the
supported reads and the assumptions on comparers.

### Merging and compacting sorted arrays

Keep the preconditions and required result in a separate spec. A
`Contract.ForAll` over an input prefix can suggest an invariant. The
prover checks it on entry and after executing one iteration from an
arbitrary state satisfying the invariant. It checks the destination of
every store and proves that the remaining work decreases. An unproved
candidate leaves the check unresolved.

**Backward merge.** In [MergeSortedArray.cs](../tests/csharp/MergeSortedArray.cs),
two cursors start at the lengths of the sorted inputs. While the second
cursor is positive, the loop writes the larger remaining element at
`i + j - 1` and decrements one cursor. The prover checks that the completed
suffix is sorted and that neither remaining input ends above the first
value in that suffix. If both arguments refer to the same array, the
length requirements imply the first input is empty. The prover checks
that the shared array stays unchanged.

Sortedness alone allows a result such as `[2, 2]` for inputs `[1]` and
`[2]`. To check multiplicities, `MergePreservesRanks` uses an arbitrary
cutoff `x`. For sorted inputs, the values at or below `x` occupy prefixes
of lengths `a` and `b`. The spec requires exactly the first `a + b` output
positions to be at or below `x`. This holds for every cutoff, determining
the number of copies of every value. The prover checks this property on
the completed suffix as the loop runs.

**Sorted array compaction.** In [RemoveDuplicates.cs](../tests/csharp/RemoveDuplicates.cs),
the read and write cursors start at one. The loop copies each new value
to the next output position. The prover relates the strictly increasing
output prefix to the input already read and checks that the unread
elements stay intact. `DistinctPrefix` compares membership of an arbitrary
integer before and after the call. Strict order and identical membership
determine the exact returned length. The unused tail is unrestricted.

These patterns use optimized C# with `int[]` parameters, scalar cursors
and direct array accesses. The recognizers use the compiled loop and
predicate instructions. Equivalent code with different control flow
can need explicit annotations.

### Compiler settings and limits

Prefer Release builds. The prover also recognizes a C# Debug loop when the
compiler stores its condition in a Boolean local used only for the immediate
branch back to the body. A condition such as `i++ < n` still changes program
state and is skipped. These checks apply to sequential and nested loops.

The prover skips switches in the same method and direct assignments to
closure fields inside the loop. Keep conditions and annotations read-only.
The arguments to `Prove` markers can still be evaluated at runtime.

## Linked node identity and order

Check an ordinary linked-list implementation with a separate C# spec.
Use the matching [annotations](../annotations/Prove.cs) and an optimized
build. The node markers throw at runtime.

```csharp
[Prove, NoThrow]
static bool ReversesNodes(ListNode? head)
{
    Prove.Assume(Prove.Acyclic(head, nameof(ListNode.next)));
    var before = Prove.Nodes(head);
    var result = new Solution().ReverseList(head);
    return Prove.SameNodes(result, before.Reverse());
}
```

Here `Assume` restricts the input to chains where following the named
field reaches null without revisiting a node. A null head is a valid empty chain.
`Nodes` snapshots **identities** before any mutation. `SameNodes` checks
the returned head, the successor of every expected node and the final
null. Equal values cannot hide a dropped, duplicated or substituted node.
Use `before` for a traversal that should preserve the chain and
`before.Skip(1)` for the tail. Only the returned chain is compared.
The [supported operations](support.md#linked-node-transformations) leave
all payloads unchanged.

You can also save the expected order before calling the implementation.
This version checks the same property.

```csharp
[Prove, NoThrow]
static bool ReversesNodes(ListNode? head)
{
    Prove.Assume(Prove.Acyclic(head, nameof(ListNode.next)));
    var expected = Prove.Nodes(head).Reverse();
    return Prove.SameNodes(new Solution().ReverseList(head), expected);
}
```

The important point is when `Nodes` runs. For a chain `A → B → null`,
a successful reversal leaves `A` pointing to null. A new snapshot of
`head` at that point would contain only `A`. DotNetProve skips a spec
that takes this snapshot after the call. Applying `Reverse` to an
already saved snapshot works on either side of the call. See the
[equivalent specs and negative tests](../tests/csharp/NodeExpressions.cs).

The checker assigns logical identities 1 through n in input order and
uses zero for null. The link field is a function of identity. After
`p.next = q`, a read through any alias of p sees q. Every other identity
keeps its earlier link. For example, reading `p.next` after overwriting it
can lose the remaining input even if the code works for a singleton.

For a reversal loop the inferred invariant splits the input at position k.
The first k nodes point backwards and the rest still point forwards.
The checker executes the actual compiled pointer operations and asks Z3
to check this invariant at entry and after a step for an arbitrary node.
It checks that n − k decreases, then compares the exit with the snapshot.
For a recursive implementation the induction hypothesis applies only to
a strictly shorter suffix. Earlier nodes are outside that call's reach.

A short concrete execution can expose a null dereference or a wrong link.
Passing these examples never establishes correctness. The proof uses a
symbolic length and a symbolic node index. A failed induction check alone
leaves the claim open. See [examples and faulty variants](../tests/csharp/NodeChains.cs).

### Reordering chain segments

To move the last node to the front, split the snapshot just before its
last node and concatenate the two parts in the desired order.

```csharp
[Prove, NoThrow]
static bool JoinTailAndPrefix(CellNode? head)
{
    Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
    var old = Prove.Nodes(head);
    return Prove.SameNodes(MoveToFront(head), old.TakeLast(1).Concat(old.SkipLast(1)));
}
```

This includes empty chains and singletons. A two-node example cannot
distinguish moving the last node to the front from moving the first node
to the back. On three nodes the expected order is C, A, B. Moving the
first node to the back gives B, C, A and fails the check.

For a loop that tests `prev.Rest!.Rest != null`, the prover checks that
at least two nodes remain starting at `prev` each time the test runs.
It checks the final link writes against the expected successor of an
arbitrary input node. A recursive implementation can use the same spec.
Each call must receive a strictly shorter suffix. The prover applies
the requested order to that suffix and keeps earlier links unchanged
until the caller edits them. Neither proof requires a maximum chain length.
See [both implementations and negative tests](../tests/csharp/ChainSegments.cs).

### Selecting a node by position

For a read-only walk, compare the returned reference with a node in the
input snapshot. This spec selects the second middle node on even lengths.

```csharp
[Prove, NoThrow]
static bool LaterMiddle(CellNode? head)
{
    Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
    var nodes = Prove.Nodes(head);
    return Middle(head) == nodes.ElementAtOrDefault(nodes.Count() / 2);
}
```

The index starts at zero. The empty input returns null. For A → B the
expected node is B, even if A and B store the same value. To select A
on this input, use `(nodes.Count() - 1) / 2` for the earlier middle.
On a proof snapshot, `Count()` denotes the mathematical length. This
rule doesn't apply to executable LINQ calls on ordinary collections.

For the usual two-pointer loop, the prover infers that after t steps
the slow cursor has followed t links and the fast cursor has followed
2t. It checks those distances against the compiled loop, including
safe field reads, progress and every exit. When the loop stops with
zero or one node left at the fast cursor, the chain length is 2t or
2t + 1. Both give the slow cursor's index t. Starting the fast cursor
one node ahead breaks this spec on a two-node chain.

See [other strides and snapshot queries](../tests/csharp/ChainLookups.cs)
and [supported index expressions](support.md#indexed-queries-on-one-chain).

## Detecting cycles in linked lists

To verify cycle detection, use `Prove.Acyclic` as a Boolean observation.
Wrapping it in `Prove.Assume` would exclude every cyclic input.

```csharp
[Prove, NoThrow]
static bool DetectsCycles(ListNode? head)
{
    bool expected = !Prove.Acyclic(head, nameof(ListNode.next));
    return new Solution().HasCycle(head) == expected;
}
```

The proof includes null, finite chains, self-loops and every finite prefix
leading to a cycle. Only reference identities matter. Equal payloads in
distinct nodes do not constitute a cycle.

A walk following a single successor on a finite heap either reaches null
or revisits an earlier node. On a chain of length n, the node at distance
d from the head is null once d reaches n. On a cycle, two distances past
the prefix identify the same node whenever they differ by a multiple of
the cycle length.

For example, suppose two cursors start at the head and move one and two
links per iteration before comparing. Choose a multiple M of the cycle
length larger than the prefix. If the walk gets to the Mth comparison,
the distances are M and 2M. Both are on the cycle and they identify the
same node. The loop must have returned by then.

The checker infers candidate distances and a stopping bound from short
executions. For arbitrary lengths, it executes the compiled branches,
reads and returns, checking null safety, cursor movement, progress and
the Boolean answer. At the proposed bound it reduces the distance of
each cursor by a multiple of the cycle length. An arbitrary function
models identities on the cycle, including the actual periodic mapping.
This can admit extra executions. A failed induction alone leaves the
proof unresolved. A repeated concrete state on a read-only walk can
demonstrate nontermination.

See [walk variants and faulty cases](../tests/csharp/PointerWalks.cs)
and the [supported predicates](support.md#read-only-walks-with-possible-cycles).

## Shared tails in linked lists

Two acyclic chains can share any suffix. State the acyclicity assumption
on each input, then describe the expected node using reference equality.
For example, this spec asks for the first common node or null.

```csharp
[Prove, NoThrow]
static bool FirstSharedNode(ListNode? a, ListNode? b)
{
    Prove.Assume(Prove.Acyclic(a, nameof(ListNode.next)));
    Prove.Assume(Prove.Acyclic(b, nameof(ListNode.next)));
    var expected = Prove.Nodes(a)
        .Intersect<ListNode>(Prove.Nodes(b), ReferenceEqualityComparer.Instance)
        .FirstOrDefault();
    return ReferenceEquals(new Solution().GetIntersectionNode(a, b), expected);
}
```

Both heads may be null or identical. The proof includes disjoint inputs,
one head inside the other chain, and chains of unequal lengths that meet
later. Node values can all be equal. The read-only operation check ensures
the method leaves the original links and payloads untouched.

Once two paths meet, each later node has the same successor on both paths.
The checker therefore models two private prefixes and one shared suffix.
All three lengths are independent nonnegative integers. The LINQ query
selects identities from these segments in sequence order.

For loops, short executions suggest which input head a cursor can return
to after reaching null. The checker builds candidate positions as functions
of the iteration number and proposes a stopping time from the segment
boundaries. Z3 checks initialization and the actual compiled loop step
for arbitrary lengths. Every running iteration must be below the bound,
and the returned identity must be correct at every possible exit up to it.
The short executions can find bugs but cannot establish a proof.

For example, take heads X and Y where Y points to X and X points to null.
If both cursors restart at X, the pair goes from (X, Y) to (null, X)
to (X, null) and back to (null, X). The prover reports a repeated state.
See the [positive and negative examples](../tests/csharp/SharedChains.cs)
and [supported queries](support.md#read-only-queries-on-two-chains).

## Merging sorted linked lists

An in-place merge should return a sorted chain containing every original
node exactly once. Checking the values alone would allow a method to
allocate replacement nodes. Save both sets of identities before the call.

```csharp
[Prove, NoThrow]
static bool SortedUnion(ListNode? a, ListNode? b)
{
    Prove.Assume(Prove.Acyclic(a, nameof(ListNode.next)));
    Prove.Assume(Prove.Acyclic(b, nameof(ListNode.next)));
    Prove.Assume(Prove.Disjoint(a, b));
    Prove.Assume(Prove.Sorted(a, nameof(ListNode.val)));
    Prove.Assume(Prove.Sorted(b, nameof(ListNode.val)));
    var before = Prove.Nodes(a).Concat(Prove.Nodes(b));
    var result = new Solution().MergeTwoLists(a, b);
    return Prove.Sorted(result, nameof(ListNode.val)) && Prove.SameNodeSet(result, before);
}
```

Both lists may be empty. `Disjoint` excludes any shared node, including
a shared suffix. Use this assumption only when the caller guarantees it.
For example, passing the same singleton twice to the usual in-place merge
makes the final assignment point that node back to itself.

`Sorted` checks nondecreasing signed integers. `SameNodeSet` checks identity
and null termination. Equal keys can appear in either order. The supported
implementation can only change links, so the original keys stay intact.

The prover infers a sorted output prefix ending at a cursor and two sorted
remainders. Together they own every input node exactly once. The last
output key must be at most each remaining head key. A link left on the
cursor may still point to a remainder until the next assignment overwrites
it. The checker executes the compiled branches and field writes with
symbolic keys. Each continuing step must strictly reduce the total number
of remaining nodes. At a return it follows the result and checks every
segment, including the final attached remainder.

For example, choosing the larger head first returns `[0, -1]` on inputs
`[0]` and `[-1]`. Dropping the second remainder loses the only node on
inputs `[]` and `[0]`. See the [working and faulty implementations](../tests/csharp/NodeSegments.cs)
and [supported operations](support.md#splicing-disjoint-sorted-chains).

### Recursive calls on disjoint chains

The same spec works for a recursive implementation. No depth bound or
extra annotation goes in the method.

```csharp
public ListNode? MergeTwoLists(ListNode? a, ListNode? b)
{
    if (a == null) return b;
    if (b == null) return a;

    if (a.val <= b.val)
    {
        a.next = MergeTwoLists(a.next, b);
        return a;
    }

    b.next = MergeTwoLists(a, b.next);
    return b;
}
```

The proof uses induction on the **total number of nodes**. When the method
selects `a`, the recursive call receives all nodes except that one. The
checker follows both arguments through the current links and verifies
that the chains are sorted, disjoint, acyclic and strictly smaller in
total. The arguments can change places. Every link outside those chains
survives the call, including a link the caller changed before recursing.

The recursive result contains exactly the nodes passed to the call. Its
first key is the minimum of those nodes, so the checker can verify that
prepending `a` keeps the chain sorted. The proof also checks the base cases
and every return against the original identity snapshot. It assumes enough
call stack.

For two distinct nodes with key zero, changing the first recursive call
to `MergeTwoLists(a.next, null)` drops the second node. Calling
`MergeTwoLists(a, b)` instead repeats the same call and heap. See the
[recursive tests](../tests/csharp/RecursiveChains.cs) and
[supported operations](support.md#splicing-disjoint-sorted-chains).

### Ownership across recursive calls

Several calls can run on the same path. The prover keeps track of which
original nodes each argument can reach and which nodes remain under the
caller's control. A call can change links within its inputs. The returned
head gives the caller access to the updated chain as a whole. A saved
pointer to the old head no longer describes a known chain.

For example, suppose `a` holds the smallest key and both lists are
nonempty. The caller can process `a.next` and `b` separately and then
merge the two results. All three calls leave out `a`, so each receives
fewer nodes than the caller. Processing all of `a` and all of `b`
separately and recursing on both results leaves the total length
unchanged. Even if the caller holds just two references, together they
still represent every input node. That termination proof stays open.

The [ownership tests](../tests/csharp/HeapFrames.cs) also cover tree
updates. For a root with a single left child, assigning that same child
to both links produces a concrete failure of the tree requirement.

## Sorting a linked list

Assume only that the input reaches null. Snapshot the original node
identities, call the sorter and check both ordering and membership.

```csharp
[Prove, NoThrow]
static bool SortedPermutation(ListNode? head)
{
    Prove.Assume(Prove.Acyclic(head, nameof(ListNode.next)));
    var before = Prove.Nodes(head);
    var result = new Solution().SortList(head);
    return Prove.Sorted(result, nameof(ListNode.val)) && Prove.SameNodeSet(result, before);
}
```

The input can contain duplicates and arbitrary signed integer keys.
The result must visit every original node exactly once in nondecreasing
order and end at null. The supported operations leave each node's key
unchanged. The spec permits either order among nodes with equal keys.

For insertion sort the outer loop takes one node from the unsorted input.
The inner loop scans the sorted output from a dummy node. At every step,
the prover checks that the scan advances and that the keys passed so far
are at most the incoming key. After the splice it checks that the output
is sorted and owns exactly its previous nodes plus the incoming node.
This catches both a reversed comparison on keys `[1, 0]` and an update
that loses an already sorted prefix. See the
[insertion sort examples](../tests/csharp/ChainSegments.cs).

For a top-down merge sort the prover combines three checks.

1. **Find the cut.** The prover infers how far each cursor advances and
   checks the compiled loop for an arbitrary input length and iteration.
   If a cursor advances past the last node, the null check must stop the
   walk before another dereference. Clearing the link at position k must
   leave two nonempty chains, so 0 < k < n for a chain of length n.
2. **Sort the parts.** The two parts are disjoint and strictly shorter.
   By induction each result is sorted and owns exactly its input nodes.
   The returned head can differ from the pointer passed to the call.
   A part can skip recursion when the prover establishes that it contains
   exactly one node. For example, cutting immediately after the head
   allows the method to sort just the tail.
3. **Combine the results.** The verifier checks the actual helper against
   the [two-chain contract](#merging-sorted-linked-lists) on arbitrary
   sorted disjoint inputs. The caller must feed both sorted parts
   to that helper and return its result.

For example, start both cursors at the head of `[1, 0]` and advance them
by one and two while the fast cursor and its successor exist. The slow
cursor finishes on the last node. Clearing its link leaves the entire
list as the first recursive argument, so the call repeats. Starting the
fast cursor one node ahead avoids this case.

See the [working and faulty implementations](../tests/csharp/PartitionedCalls.cs)
and [supported operations](support.md#sorting-a-single-chain). A failure
of the general helper contract can leave the caller unresolved if the
caller only supplies a narrower class of inputs.

## Binary tree identity and mirroring

For a recursive transformation, state the two child fields and save the
original links. The compiler can reorder local variables or use tuple
assignment. The prover follows the field accesses in the compiled method.

```csharp
[Prove, NoThrow]
static bool MirrorsEveryNode(TreeNode? root)
{
    Prove.Assume(Prove.IsTree(root, nameof(TreeNode.left), nameof(TreeNode.right)));
    var before = Prove.TreeNodes(root);
    return Prove.Mirrored(new Solution().InvertTree(root), before);
}
```

`IsTree` allows null or a finite tree with a unique path to each node.
This excludes cycles and shared children. `Mirrored` requires the same
root identity and the two original children exchanged **at every node**.
For a traversal that should preserve the structure, use `Prove.SameTree`
instead. The tree markers throw at runtime.

The proof covers both null and non-null roots. For a non-null root,
the two nonempty subtrees are disjoint and strictly smaller. Each
recursive call must receive a child or null. It preserves that child's
identity, and its writes are confined to that subtree. The checker tracks
the effect of each call on each subtree and checks the final root links.
Swapping only the root links leaves deeper nodes unchanged. Reading one
child after overwriting its field can process the same subtree twice.
See [tree examples](../tests/csharp/NodeTrees.cs) and the
[supported transformations](support.md#binary-tree-transformations).

### Rearranging children at every node

For a tree with more than two children, list the fields in order in
`IsTree`. Use `PermutedChildren` to specify which **original** child
belongs in each output position. For example, this spec checks a
clockwise quarter turn at every level of a quadtree.

```csharp
[Prove, NoThrow]
static bool EveryQuadrant(Quad? root)
{
    Prove.Assume(Prove.IsTree(root, nameof(Quad.NW), nameof(Quad.NE), nameof(Quad.SE), nameof(Quad.SW)));
    var before = Prove.TreeNodes(root);
    var result = new Solution().RotateClockwise(root);
    return Prove.PermutedChildren(result, before,
        nameof(Quad.SW), nameof(Quad.NW), nameof(Quad.NE), nameof(Quad.SE));
}
```

The new northwest field receives the old southwest child. The new
northeast field receives the old northwest child, and so on. All nodes
keep their identities, including the root. For the reverse field order
use `Mirrored`. With three children, the middle child stays in its slot
and its own children must still be mirrored.

The prover checks the empty tree and every combination of present and
absent children at a nonempty root. Each present child stands for an
arbitrary finite subtree. At a recursive call the prover checks that the
argument is smaller, then applies the specified permutation to that
subtree. A saved reference and a field pointing to the same child see
the same changes.

For example, rotating three children from `[A, B, C]` to `[B, C, A]`
twice gives `[C, A, B]`. In the [double rotation test](../tests/csharp/RecursiveShapes.cs),
the root's middle child has just one child of its own, also in the
middle. Visiting the same subtree twice puts that grandchild last.
The spec requires it first. The prover replays the compiled method on
the three nodes before reporting the counterexample.

### Trees with array or list children

Use a single field name in `IsTree` when the field holds an array or
`List<T>` of child references. The length may differ at every node.
For example, this method mirrors the tree by visiting the children and
then reversing their order.

```csharp
public class Node
{
    public List<Node?> Children = [];
}

static Node? Mirror(Node? root)
{
    if (root == null) return null;
    foreach (var child in root.Children)
        Mirror(child);
    root.Children.Reverse();
    return root;
}

[Prove, NoThrow]
static bool MirrorsChildren(Node? root)
{
    Prove.Assume(Prove.IsTree(root, nameof(Node.Children)));
    var before = Prove.TreeNodes(root);
    return Prove.Mirrored(Mirror(root), before);
}
```

The input may be null. Each node must have a non-null collection, which
can be empty or contain null slots. Each reachable node has a unique
path from the root. Nodes can share empty collections. The proof assumes
enough call stack.

The prover follows one arbitrary original slot. After a reversal, slot
`j` appears at `Count - 1 - j`. A recursive call on its child reverses
the order throughout that subtree while preserving the child identity.
Each iteration must advance the cursor and establish the expected
orientation for the visited part. Since the original slot was arbitrary,
this covers every child without a fixed limit on the number of visits.

For instance, skipping the first child leaves the root's order correct.
Give that child two distinct leaves and their order exposes the error.
See the [array and list tests](../tests/csharp/ChildCollections.cs) and
[supported loop forms](support.md#child-collections).

### Editing child collections

An indexed edit can change which nodes are reachable. Check the child
count, the identity at the edited slot and the order of every retained
child. A count alone would miss a method that always removes slot zero.
The following spec checks insertion at the root for every signed index.

```csharp
[Prove, NoThrow]
static bool Insertion(Node? root, int index, Node? child)
{
    Prove.Assume(Prove.IsTree(root, nameof(Node.Children)));
    Prove.Assume(Prove.IsTree(child, nameof(Node.Children)));
    Prove.Assume(Prove.DisjointTrees(root, child));
    var before = Prove.TreeNodes(root);
    TreeEditor.Insert(root, index, child);
    return Prove.ChildInserted(root, before, index, child);
}
```

`DisjointTrees` requires separate nodes and mutable child collections.
Use it only when callers provide that separation. For example, if two
roots share one empty list, inserting the second root under the first
also makes the second root its own child.

| Postcondition | Expected change |
| --- | --- |
| `ChildInserted(root, before, index, child)` | Insert before the specified slot. An index equal to the count appends. |
| `ChildRemoved(root, before, index)` | Drop the specified slot and shift all later slots left. |
| `ChildReplaced(root, before, index, child)` | Change only the specified slot. |
| `ChildRemovedAtEveryNode(root, before, index)` | Remove that slot wherever it exists throughout the retained tree. |

A null child still occupies a slot. A null root or an invalid index
leaves the root's slots unchanged. For the recursive rule the descendants
can still change. For example, a parent with one child has no slot 1,
but that child might have two children. Stopping the traversal at the
parent would leave an extra grandchild.

```csharp
static void Prune(Node? root, int index)
{
    if (root == null) return;
    if (index >= 0 && index < root.Children.Count)
        root.Children.RemoveAt(index);
    foreach (var child in root.Children)
        Prune(child, index);
}

[Prove, NoThrow]
static bool RecursiveRemoval(Node? root, int index)
{
    Prove.Assume(Prove.IsTree(root, nameof(Node.Children)));
    var before = Prove.TreeNodes(root);
    Prune(root, index);
    return Prove.ChildRemovedAtEveryNode(root, before, index);
}
```

For removal at index `i`, the verifier follows a retained child at
original position `j`. If `j > i` and the removal happened, the child
must now occupy `j - 1`. Otherwise it stays at `j`. The traversal proof
uses the current position to check that each retained subtree is
processed exactly once. Removed subtrees can leave the result before
or after the recursive calls. The recursive spec makes no promise
about their final contents.

See the [working and faulty edits](../tests/csharp/ChildEdits.cs) and
[supported child edits](support.md#indexed-child-edits).

### Moving a subtree

A move can change two child lists, or just one when both arguments
refer to the same parent. Use a single forest snapshot to cover both.
Each node owns its list, each non-null child has one parent, and the
forest is finite and acyclic. Either input can be null. The inputs
can be identical, related by ancestry or in separate branches.

```csharp
[Prove, NoThrow]
static bool Transfer(Node? source, int from, Node? destination, int to)
{
    Prove.Assume(Prove.IsForest(source, destination, nameof(Node.Children)));
    var before = Prove.ForestNodes(source, destination);
    Move(source, from, destination, to);
    return Prove.ChildMoved(source, from, destination, to, before);
}
```

The destination index is measured **after removal**. Moving slot 0
to slot 2 of `[A, B, C]` gives `[B, C, A]`. Moving it to slot 3 is
invalid. A null child is a slot too. A missing parent, an invalid
index or a destination inside the selected subtree must leave the
forest unchanged.

Checking `child == destination` alone misses a grandchild. A recursive
search can guard the move without any loop annotations.

```csharp
static bool Contains(Node? root, Node target)
{
    if (root == null) return false;
    if (root == target) return true;
    for (int k = 0; k < root.Children.Count; k++)
        if (Contains(root.Children[k], target)) return true;
    return false;
}

static void Move(Node? source, int from, Node? destination, int to)
{
    if (source == null || destination == null) return;
    if ((uint)from >= (uint)source.Children.Count) return;
    int limit = destination.Children.Count;
    if (source == destination) limit--;
    if ((uint)to > (uint)limit) return;
    var child = source.Children[from];
    if (Contains(child, destination)) return;
    source.Children.RemoveAt(from);
    destination.Children.Insert(to, child);
}
```

The prover checks that each search call descends to a child and that a
completed search prefix contains no match. It follows the selected slot
and every retained sibling by identity. Only the two parents' lists can
change. This preserves the interiors of all transferred subtrees.

If the caller guarantees a legal move, add
`Prove.Assume(Prove.CanMoveChild(source, from, destination, to))`
before the snapshot. This excludes invalid indices, missing parents and
cycle-producing moves. It still permits reordering under one parent.
See the [positive and negative tests](../tests/csharp/ChildMoves.cs)
and [support limits](support.md#subtree-moves).

## Strict in-order tree keys

A binary search tree with distinct keys has a strictly increasing
in-order traversal. Use this property as an independent check of a
recursive validator that passes bounds down the tree.

```csharp
[Prove, NoThrow]
static bool MatchesInOrder(TreeNode? root)
{
    Prove.Assume(Prove.IsTree(root, nameof(TreeNode.left), nameof(TreeNode.right)));
    bool expected = Prove.StrictlyIncreasingInOrder(root, nameof(TreeNode.val));
    return new Solution().IsValidBST(root) == expected;
}
```

Only the tree shape is assumed. Invalid orderings and duplicates are
part of the domain. The empty tree qualifies. The marker reads the named
signed integer field in left subtree, root, right subtree order.

The verifier summarizes a nonempty traversal by its first key, last key
and whether it increases strictly. Combining two children with the root
requires both children to be ordered. The last key on the left must be
less than the root, and the first on the right must be greater. Each
condition applies when that child exists.

For the recursive helper, the verifier checks a stronger claim for any
pair of signed 64-bit bounds. A nonempty traversal must increase strictly
and both endpoints must lie inside the open interval. The verifier checks
the empty case, then executes the compiled helper with arbitrary child
summaries. Every recursive call must descend. It checks the public method
separately, including its initial bounds. The proof assumes sufficient
call stack and has no fixed depth limit.

For example, let the root be 0 and its left child be −1. Give that child
a right child of 0. A validator that forgets the upper bound when moving
right accepts this tree. The traversal is `[-1, 0, 0]`. A counterexample
prints this tree in preorder as `[0,-1,_,0,_,_,_]`, with `_` for null.
Also check a singleton with key `int.MinValue`. An exclusive lower bound
of `int.MinValue` rejects this valid input.

See the [working and faulty implementations](../tests/csharp/TreeOrder.cs)
and [supported tree predicates](support.md#tree-order-predicates).

## Removing a key from a binary search tree

Assume a finite tree with strictly increasing in-order keys. Take a
snapshot of those keys before the call, remove the requested key from
the snapshot and compare against the returned tree.

```csharp
[Prove, NoThrow]
static bool PreservesOtherKeys(TreeNode? root, int key)
{
    Prove.Assume(Prove.IsTree(root, nameof(TreeNode.left), nameof(TreeNode.right)));
    Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(TreeNode.val)));
    var expected = Prove.TreeKeys(root, nameof(TreeNode.val));
    expected.Remove(key);
    var result = new Solution().DeleteNode(root, key);
    return Prove.StrictlyIncreasingInOrder(result, nameof(TreeNode.val))
        && expected.SetEquals(Prove.TreeKeys(result, nameof(TreeNode.val)));
}
```

The spec allows every signed integer as a request. If the key is absent,
the set must stay unchanged. It leaves the final shape and the choice of
which node to unlink open. A method may copy a successor or predecessor
key into the original node. Strict ordering excludes duplicates, which a
set comparison alone would miss.

The prover chooses an arbitrary signed integer as a probe. For each
nonempty child subtree, it tracks the minimum, maximum and whether the
probe is present. A recursive call on a child can only affect that
subtree. By induction, the returned subtree contains the probe exactly
when it was present before the call and differs from the key passed to
that call. The verifier checks this rule again at every return of the
caller. It checks the ordering of every retained key relative to the
updated root and excludes repeated subtrees.

The same [ownership rules](#ownership-across-recursive-calls) allow
updates on both children. A later call can take the returned subtree,
even when deleting a key may have emptied it. Reusing a saved pointer
to the original child leaves the proof open.

A cursor that repeatedly follows left children preserves the minimum key
and descends into a smaller subtree at every step. When the next link is
null, the cursor holds that minimum. Following right children gives the
maximum. The proof checks the compiled loop guard and cursor update.

For example, delete 0 from a root with children −1 and 1. If the method
copies 1 and then tries to delete 0 from the right subtree, the result
visits `[-1, 1, 1]`. The set is correct, but strict ordering fails.

See the [successor and predecessor implementations and faulty cases](../tests/csharp/TreeSets.cs)
and [supported updates](support.md#ordered-tree-updates).

## Prefix sets

Use a single call in a parameterless spec to check an array-backed C#
trie against a set of strings. Keep the implementation free of annotations.

```csharp
[Prove, NoThrow, NoOverflow]
static void PrefixTree() => Prove.PrefixSet<Trie>(
    nameof(Trie.Insert), nameof(Trie.Search), nameof(Trie.StartsWith),
    'a', 'z', 2000);
```

The check starts with a new instance. For every finite sequential history
of the three named operations, insertion adds a word to the set, search
tests membership, and the prefix query asks whether **any** stored word
starts with the argument. Every argument is a non-null string with length
from one through the specified maximum. Each UTF-16 code unit lies between
the two character bounds, inclusive. Equality is ordinal.

For example, after inserting `"apple"`, searching for `"app"` must return
false and testing it as a prefix must return true. Inserting `"app"` makes
both queries true and preserves `"apple"`. A search that only checks for
a path fails on the first query. Replacing an existing child with a fresh
node loses the longer word.

The checker reads both constructors and the compiled string traversals.
The same field and alias model used for lists and binary trees follows
the child update for a missing slot and an occupied slot, tracking whether
the node is fresh or shared with the old tree. For an arbitrary nonempty
probe, a path must exist exactly when the probe is a prefix, and the last
node must be terminal exactly when the probe is in the set. The empty root
establishes both properties. For insertion, Z3 checks the child indexes,
cursor progress and the two properties after a step, applying the induction
hypothesis to shorter suffixes. The checker evaluates the query code on a
missing path, an inserted word and, when possible, a proper prefix. Queries
must leave the tree unchanged, so the properties hold across calls.

Use the matching [C# annotations](../annotations/Prove.cs) in the proof
build. The marker throws if executed. See the [compiled forms](support.md#array-backed-prefix-sets)
and [positive and negative tests](../tests/csharp/Trie.cs).

## Counting connected components

For an optimized C# flood fill, state the grid domain and the required
count in a separate spec. The [grid example](../tests/csharp/GridComponents.cs)
uses an ordinary queue and a visited matrix.

```csharp
[Prove, NoThrow, NoOverflow]
static bool CountsComponents(char[][] grid)
{
    Prove.Assume(Prove.BinaryGrid(grid, 300, 300));
    int expected = Prove.Components4(grid, '1');
    return CountRegions(grid) == expected;
}
```

`BinaryGrid` requires a non-null rectangle with non-null rows, both dimensions
between one and the stated limits, and only `'0'` and `'1'` cells. Rows may
share storage. `Components4` counts maximal groups of the chosen character
connected by horizontal or vertical steps. Two diagonally touching cells
in `10 / 01` form two groups of ones. Both markers throw if run directly.
Use the matching [C# annotations](../annotations/Prove.cs) in the proof build.

The checker reads the scan order, worklist operations, coordinate offsets,
guards and counter updates from the compiled method. It uses a finite graph
argument for the [supported traversal](support.md#binary-grid-traversals).

1. For an arbitrary cell, the search starts exactly when that cell has the
   selected value and has not been visited. Each new cell is marked before
   it enters the worklist.
2. For an arbitrary edge, once a cell has been processed, its matching
   neighbour has been marked. Each discovery stays in the starting
   component. At exhaustion, a path to a missed cell would have a first
   missed edge, contradicting the edge property.
3. Each removal decreases the number of unmarked cells plus the number
   waiting. A discovery trades an unmarked cell for a waiting one. Thus
   the worklist empties even if the grid contains cycles.
4. At each scan position, the counter plus the number of components still
   unvisited equals the initial count. The complete scan leaves none
   unvisited. The spec checks the actual return expression.

The checker validates the compiled control flow and four directions.
Z3 checks the resulting local conditions, including the guards, edge
invariant, progress and counter arithmetic. A changed guard that breaks
induction leaves the proof unresolved. A wrong return value can fail the
spec even when the traversal itself is correct.

## Nested loops

Give each loop its own invariant and decreasing measure. This example counts
every cell in a rectangle for any nonnegative pair of `int` dimensions,
including zero rows or columns. The 64-bit counters can hold the product.

```csharp
public static long CountCells(int rows, int cols)
{
    Contract.Requires(rows >= 0 && cols >= 0);
    Contract.Ensures(Contract.Result<long>() == (long)rows * cols);
    long count = 0;
    for (long i = 0; i != rows; i++)
    {
        Prove.Invariant(0 <= i && i <= rows);
        Prove.Invariant(count == i * cols);
        Prove.Decreases(rows - i);
        for (long j = 0; j != cols; j++)
        {
            Prove.Invariant(0 <= j && j <= cols);
            Prove.Invariant(count == i * cols + j);
            Prove.Decreases(cols - j);
            count++;
        }
    }
    return count;
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

let countCells (rows: int) (cols: int) =
    Contract.Requires(rows >= 0 && cols >= 0)
    Contract.Ensures(Contract.Result<int64>() = int64 rows * int64 cols)
    let mutable count = 0L
    let mutable i = 0L
    while i <> int64 rows do
        Prove.Invariant(0L <= i && i <= int64 rows)
        Prove.Invariant((count = i * int64 cols))
        Prove.Decreases(int64 rows - i)
        for j = cols downto 1 do
            Prove.Invariant(1 <= j && j <= cols)
            Prove.Invariant((count = i * int64 cols + int64 cols - int64 j))
            Prove.Decreases(int64 j)
            count <- count + 1L
        i <- i + 1L
    count
```

The outer invariant counts completed rows. The inner invariant adds the
columns already visited in the current row. In C# the column index counts
up from zero, so `j` columns are complete. In F# it counts down from
`cols`, so `cols - j` columns are complete. Finishing the row and advancing
`i` restores the outer invariant. Each loop proves termination separately.

The [C#](../tests/csharp/NestedLoops.cs) and [F#](../tests/fsharp/NestedLoops.fs)
tests also prove a nested array update with `Contract.ForAll` at both levels.

An outer loop must account for variables assigned by its inner loops. A
write must satisfy every enclosing `Prove.Modifies` declaration. An inner
`break` resumes the enclosing body, and a `return` leaves the method.
Annotate every loop inside an annotated loop. An unannotated inner back
edge causes the proof to be skipped. Fully unannotated loops retain their
existing unrolling limit.

An [in-place quicksort](../tests/csharp/QuickSort.cs) can swap two array elements
inside an annotated loop with `(a[i], a[j]) = (a[j], a[i]);`. The compiler may
use a temporary reference for the swap. Each read of that reference must follow
an assignment in the same basic block. Both writes must satisfy the loop's
frame, and both indices must be in bounds. Carrying a reference from one
iteration to the next can still cause a skipped proof.

## Array frame conditions

`Prove.Modifies(a, lo, hi)` permits writes to the elements of `a` from `lo`
through `hi - 1`. The verifier checks that the array exists on entry and that
`0 <= lo <= hi <= a.Length`. Equal bounds permit no writes. Define
`CONTRACTS_FULL` so the compiler includes the declaration.

Put it after the method's preconditions. Here a caller knows that clearing a
segment leaves every element outside it untouched. The postcondition tells
the caller what happens inside.

```csharp
public static void ClearSegment(int[] a, int lo, int hi)
{
    Contract.Requires(0 <= lo && lo <= hi && hi <= a.Length);
    Prove.Modifies(a, lo, hi);
    Contract.Ensures(Contract.ForAll(lo, hi, k => a[k] == 0));
    for (int i = lo; i < hi; i++)
    {
        Prove.Invariant(lo <= i && i <= hi);
        Prove.Invariant(Contract.ForAll(lo, i, k => a[k] == 0));
        Prove.Decreases((long)hi - i);
        a[i] = 0;
    }
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

let clearSegment (a: int[]) (lo: int) (hi: int) =
    Contract.Requires(0 <= lo && lo <= hi && hi <= a.Length)
    Prove.Modifies(a, lo, hi)
    Contract.Ensures(Contract.ForAll(lo, hi, fun k -> a.[k] = 0))
    for i = lo to hi - 1 do
        Prove.Invariant(lo <= i && i <= hi)
        Prove.Invariant(Contract.ForAll(lo, i, fun k -> a.[k] = 0))
        Prove.Decreases(int64 hi - int64 i)
        a.[i] <- 0
```

For a single loop, put the declaration between `Prove.Invariant` and
`Prove.Decreases`. Here the loop frame is enough to prove the first element
is unchanged for every nonempty array.

```csharp
[Prove]
static bool LoopOnly(int[] a)
{
    Prove.Assume(a.Length > 0);
    int old = a[0];
    for (int i = 1; i < a.Length; i++)
    {
        Prove.Invariant(1 <= i && i <= a.Length);
        Prove.Modifies(a, 1, a.Length);
        Prove.Decreases((long)a.Length - i);
        a[i] = 0;
    }
    return a[0] == old;
}
```

<div class="fs-alt"></div>

```fsharp
[<Prove>]
let loopOnly (a: int[]) =
    Prove.Assume(a.Length > 0)
    let old = a.[0]
    for i = a.Length - 1 downto 1 do
        Prove.Invariant(1 <= i && i < a.Length)
        Prove.Modifies(a, 1, a.Length)
        Prove.Decreases(int64 i)
        a.[i] <- 0
    a.[0] = old
```

The frame is fixed on entry to the method or loop. Repeat the declaration to
permit several segments on one or more arrays. A loop must respect its own
frame, any enclosing loop frames and its method's frame. Writes through aliases count, even if the
code restores the original value. Local scalar updates and new allocations
are allowed.

A helper with a contract that may write memory needs its own frame inside a
framed method or loop. The verifier checks that the helper's permissions fit
the caller's and skips the proof if those permissions are missing. Helpers
without contracts are checked inline. See the [C#](../tests/csharp/Modifies.cs)
and [F#](../tests/fsharp/Modifies.fs) proofs and counterexamples.

## Permutations of byte arrays

`Prove.EnsuresPermutation(a)` is a postcondition on a whole, non-null `byte[]` present on
entry. Put it beside the other contracts. For a subrange, use
`Prove.Modifies(a, lo, hi)` to protect elements outside it, as in [QuickSort.cs](../examples/quicksort/QuickSort.cs).

Swapping two elements preserves the count of every byte, even when the
indices coincide or the two bytes have the same value.

```csharp
public static void Swap(byte[] a, int x, int y)
{
    Contract.Requires(x >= 0 && x < a.Length && y >= 0 && y < a.Length);
    Prove.EnsuresPermutation(a);
    byte tmp = a[x];
    a[x] = a[y];
    a[y] = tmp;
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

let swap (a: byte[]) (x: int) (y: int) =
    Contract.Requires(x >= 0 && x < a.Length && y >= 0 && y < a.Length)
    Prove.EnsuresPermutation(a)
    let tmp = a.[x]
    a.[x] <- a.[y]
    a.[y] <- tmp
```

The prover chooses an arbitrary byte value and tracks its count through writes. A write
subtracts one if it replaces that value and adds one if it stores that value. The initial
count can be unknown because only the change matters. At a call the caller can rely on a
callee's permutation contract. Without it a call that may write the array can lose the
count information. Other element types are currently unsupported.
