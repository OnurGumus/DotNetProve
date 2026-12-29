# Check F# list pipelines

Your payroll code filters a list, maps it and adds up the result. Does it
still give the right answer for an empty list, for a repeated entry, or for
someone earning exactly the cutoff? A unit test covers the lists you thought
of. Most checks on this page cover lists of any
length.

The page starts with `List.fold` and moves on to larger pipelines:

- [Folding a list of payments](#folding-a-list-of-payments): keep a balance
  from going negative.
- [Higher-order folds](#higher-order-folds-in-f): pass a function to a helper
  that folds.
- [Filter, map and fold together](#checking-a-list-pipeline): test the exact
  rule as well as the bounds, and check which elements get evaluated.
- [Filtering records by a total](#filtering-records-by-a-total): each record
  has its own list to add up.
- [Raising a cutoff](#raising-a-filter-cutoff): nobody who qualified before is
  lost.
- [Checking an exact filter](#checking-an-exact-filter): nothing is missing,
  added or reordered.
- [Before and after a map](#comparing-a-list-before-and-after-a-map): compare
  each element with its update.

For a lookup of supported element types and operations, see the
[F# lists reference](../reference/fsharp-lists.md).

The proof results here refer to F# lists unless a section explicitly covers
C#. The C# tabs use LINQ to show the corresponding computations. They use
arrays where the code needs indexing or a stable snapshot. `ToArray()` runs
a query immediately, as F# `List.map` does. The F# list markers have their
own proof rules, so a LINQ translation can leave the proof open.

## Folding a list of payments

An account pays a list of bills. It should skip any payment that isn't
positive or that exceeds the remaining balance. Can the balance ever go below
zero? The same rule works with a C# `List<int>` or an F# `int list`:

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

A fold goes through the list and carries one value along. Three words describe
it on this page:

- The **seed** is the starting value, here `balance`.
- The **accumulator** is the value carried from one element to the next, here
  `left`.
- The **folder** is the function that takes the accumulator and an element and
  returns the next accumulator.

Take a balance of 10 and payments `[4; 7]`. The first payment fits and leaves
6. The second is more than 6, so it is skipped and the balance stays 6. The
proof says that no balance and no list of payments can end below zero.

### Filter before you fold

In F#, you can also filter the list before folding. This example sums
only positive credits and checks that the 64-bit total stays nonnegative.

```csharp
[Prove]
static bool FilteredCredits(int[] payments) =>
    payments.Where(p => p > 0).Aggregate(0L, (total, p) => checked(total + p)) >= 0L;
```

<div class="fs-alt"></div>

```fsharp
[<Prove>]
let filteredCredits (payments: int list) =
    payments
    |> List.filter (fun p -> p > 0)
    |> List.fold (fun total p -> Checked.(+) total (int64 p)) 0L
    |> fun total -> total >= 0L
```

For `[5; -3; 2]` the filter keeps 5 and 2, and the fold returns 7. `Checked.(+)`
throws if the addition overflows, so the proof also shows that it never does.

### Rules for these folds

- Elements are processed from left to right.
- If no elements qualify, the result is the seed.
- Use a read-only folder, meaning one that only computes its result and writes
  nothing. A folder that changes the list is unsupported.
- The [array fold rules](totals.md#folds-over-arrays) for accumulators and
  induction apply here too. **Induction** is how the prover covers every
  length: it shows that a fact holds for the seed, then that one more element
  can't break it.
- For lists proved to have at most eight items, the prover runs each step
  instead of using induction. That threshold of eight uses the length of the
  source list, before filtering.
- F# `List.filter` is eager: it runs its predicate on every element right
  away. Both a match and a miss lead to the next element. A checked cast that
  overflows inside the predicate stops the filter, even when the caller ignores
  the resulting list.

### Using a C# `List<T>`

You can skip this part if you use only F# lists. Immutable F# lists need no
guard.

A subclass of `List<T>` can change what LINQ enumerates while leaving
`Count` and the indexer unchanged. That is why the C# spec above has a second
condition. For a list parameter, guard the call with
`xs.GetType() == typeof(List<int>)`, using the actual element type. This limits
the proof to ordinary lists. A list created with `new List<T>()` already has the
exact type.

A C# list is also mutable. The prover includes any earlier changes to its count
and elements at the point where you call the fold.

See the [C#](../../tests/csharp/ListFolds.cs) and [F#](../../tests/fsharp/ListFolds.fs)
specs for order-sensitive calculations, counting and counterexamples.

## Higher-order folds in F#

A higher-order function takes another function as an argument. Your own helper
can take the folder itself, or a predicate that the folder calls. The prover
follows the actual function that the caller supplies.

This [counting example](../../tests/functions-fsharp/HigherOrder.fs) counts the
elements that a caller's predicate accepts:

```csharp
static int CountList(Func<int, bool> accept, int[] xs) =>
    xs.Aggregate(0, (n, x) => accept(x) ? n + 1 : n);

[Prove, NoOverflow]
static bool CapturedPredicate(int limit, int[] xs)
{
    int n = CountList(x => x >= limit, xs);
    return n >= 0 && n <= xs.Length;
}
```

<div class="fs-alt"></div>

```fsharp
let countList (accept: int -> bool) (xs: int list) =
    List.fold (fun n x -> if accept x then n + 1 else n) 0 xs

[<Prove; NoOverflow>]
let capturedPredicate limit (xs: int list) =
    let n = countList (fun x -> x >= limit) xs
    n >= 0 && n <= xs.Length
```

With a limit of 3 and the list `[1; 3; 5]`, the count is 2, which lies between
0 and the length 3. The spec checks both bounds for every list length, including
zero. `NoOverflow` adds a check that `n + 1` never overflows.

### Folding from the end

`List.foldBack` and `Array.foldBack` visit the last element first and pass
the element before the accumulator. This spec comes from the same file:

```csharp
[Prove]
static bool ReverseDigits()
{
    var list = new List<int> { 1, 2, 3 };
    int[] array = [1, 2, 3];
    return list.AsEnumerable().Reverse().Aggregate(4, (n, x) => n * 10 + x) == 4321 &&
        array.Reverse().Aggregate(4, (n, x) => n * 10 + x) == 4321;
}
```

<div class="fs-alt"></div>

```fsharp
[<Prove>]
let reverseDigits () =
    List.foldBack (fun x n -> n * 10 + x) [1; 2; 3] 4 = 4321 &&
    Array.foldBack (fun x n -> n * 10 + x) [|1; 2; 3|] 4 = 4321
```

Starting from 4, the fold visits 3, then 2, then 1, so the accumulator goes 4,
43, 432, 4321. A sum would give the same answer in either direction. Use an
order-sensitive example like this to catch a reversed traversal.

### Folders that change a variable

A folder can write to a variable outside it. Whether the prover can follow
those writes depends on the list. Both of these specs come from the same file:

```csharp
static int RunList(Func<int, int, int> step, int[] xs) => xs.Aggregate(0, step);

[Prove]
static bool OrderedCapture()
{
    int seen = 0;
    int result = RunList((n, x) => { seen = seen * 10 + x; return n + x; }, [1, 2, 3]);
    return seen == 123 && result == 6;
}

[Prove]
static bool ChangingCapture(int[] xs)
{
    int n = 0;
    int result = CountList(_ => { n++; return true; }, xs);
    return n == 0 && result == xs.Length;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/functions-fsharp/HigherOrder.fs"
let runList (step: int -> int -> int) (xs: int list) = List.fold step 0 xs

[<Prove>]
let orderedCapture () =
    let mutable seen = 0
    let result = runList (fun n x -> seen <- seen * 10 + x; n + x) [1; 2; 3]
    seen = 123 && result = 6

[<ProveFails("skipped: fold requires a read-only accumulator function")>]
let changingCapture (xs: int list) =
    let mutable n = 0
    let result = countList (fun _ -> n <- n + 1; true) xs
    n = 0 && result = xs.Length
```

- `orderedCapture` is proved. With a concrete input of up to eight elements and
  an accumulator that is a single simple value, the prover can run the folder in
  order and track writes to captured variables. A captured variable is one that
  the function uses from the code around it.
- `changingCapture` is skipped. Its list can have any length, so the prover uses
  induction. Induction over longer inputs carries only the accumulator, and `n`
  isn't part of it.

To fix a skip like this, move the changing state into the accumulator. Put
justified assumptions before the fold, not inside the folder. A skipped callback
leaves the property unresolved: it is neither proved nor refuted.

## Checking a list pipeline

A live unit scores one hit when its power exceeds the target's armor. The
pipeline below keeps the live units, turns each into 1 or 0, and adds them up.
`calculateDamage armor` supplies only the first argument, so the result is a
function that still waits for a unit. This is called partial application.

```csharp
sealed record UnitStats(int Hp, int Power);

static bool IsAlive(UnitStats unit) => unit.Hp > 0;
static int CalculateDamage(int armor, UnitStats unit) => unit.Power > armor ? 1 : 0;

static int DamageFromUnits(int armor, UnitStats[] units) =>
    units.Where(IsAlive).Select(u => CalculateDamage(armor, u)).Aggregate(0, (n, x) => n + x);

[Prove, NoOverflow]
static bool DamageBounds(int armor, UnitStats[] units)
{
    int n = DamageFromUnits(armor, units);
    return n >= 0 && n <= units.Length;
}
```

<div class="fs-alt"></div>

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

The bound holds for every list length.

### Check the exact rule too

An implementation that always returns zero would also pass `damageBounds`. Check
a single unit against the exact rule, including equal power and armor. Then
repeat a live unit to check that both occurrences count. The
[pipeline tests](../../tests/functions-fsharp/Pipelines.fs) do the second part
like this:

```csharp
[Prove]
static bool RepeatedUnit(int armor, UnitStats u) =>
    DamageFromUnits(armor, [u, new UnitStats(0, 10), u]) ==
        (u.Hp > 0 && u.Power > armor ? 2 : 0);
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/functions-fsharp/Pipelines.fs"
[<Prove>]
let repeatedUnit armor (u: UnitStats) =
    damageFromUnits armor [u; { Hp = 0; Power = 10 }; u] =
        (if u.Hp > 0 && u.Power > armor then 2 else 0)
```

With armor 3 and a live unit of power 4, both copies of `u` count and the unit
with no health doesn't, so the answer is 2. With power 3 the answer is 0,
because equal power isn't enough.

### Order of evaluation matters

Filtering out zero before mapping `fun x -> 6 / x` avoids division by zero.
Mapping first still evaluates zero, even if a later stage ignores the result.
The pipeline tests have one spec for each order:

```csharp
static bool Positive(int x) => x > 0;

[NoThrow]
static int ExcludedZero(int[] xs) =>
    xs.Where(Positive).Select(x => 6 / x).Aggregate(0, (n, x) => n + x);

static int Divide(int x) => 6 / x;

[NoThrow, ProveFails("divides by zero")]
static int EagerMap()
{
    var mapped = new[] { 1, 0 }.Select(Divide).ToArray();
    return mapped.Where(Positive).Aggregate(0, (n, x) => n + x);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/functions-fsharp/Pipelines.fs"
[<NoThrow>]
let excludedZero (xs: int list) =
    xs |> List.filter positive |> List.map (fun x -> 6 / x) |> List.fold (+) 0

let divide x = 6 / x

[<NoThrow; ProveFails("divides by zero")>]
let eagerMap () =
    let mapped = List.map divide [1; 0]
    mapped |> List.filter positive |> List.fold (+) 0
```

`excludedZero` is proved for every list: no division by zero can happen. `eagerMap` fails with
`divides by zero`, because `List.map` reaches the 0 before the filter runs.

Some functions stop early instead:

| Function | Stops at |
| --- | --- |
| `List.tryFind` | The first match. |
| `List.exists` | The first true result. |
| `List.forall` | The first false result. |

When you check a search with `List.tryFind`, test a miss, two different matches
and a later element that would throw if visited.

## Filtering records by a total

To find and fix a missing boundary case, start with
[the income cutoff guide](../how-to/check-income.md). The example below
explains why the corrected check works for long lists.

A benefit goes to people whose total income is at most 10,000. Each person has
their own list of incomes, so there is a list inside every element of the
outer list. The [executable specs](../../tests/fsharp/IncomeLists.fs) use both
kinds of income, freelance and salary, when calculating a person's total.

```csharp
abstract record Income(decimal Amount);
sealed record Freelancer(decimal Fee) : Income(Fee);
sealed record Salary(decimal Pay) : Income(Pay);
sealed record Person(string Name, Income[] Incomes);

static decimal Total(Person p) => p.Incomes.Sum(i => i.Amount);
static bool InRange(Income i) => i.Amount >= 0m && i.Amount <= 100_000m;
static bool Valid(Person p) => p.Incomes.All(InRange);

static Person[] EligibleAt(decimal cutoff, Person[] people) =>
    people.Where(p => Total(p) <= cutoff).ToArray();

static Person[] Eligible(Person[] people) => EligibleAt(10_000m, people);

[Prove]
static bool CorrectFilter(Person[] people)
{
    Prove.Assume(people.All(Valid));
    return Eligible(people).SequenceEqual(people.Where(p => Total(p) <= 10_000m));
}

[Prove]
static bool NonnegativeTotal(Person p)
{
    Prove.Assume(Valid(p));
    return Total(p) >= 0m;
}

[Prove]
static bool BoundedTotal(Person p)
{
    Prove.Assume(Valid(p));
    return Total(p) <= p.Incomes.Length * 100_000m;
}

[Prove]
static bool MonotoneTotal(Person p, Income income)
{
    Prove.Assume(p.Incomes.Length < int.MaxValue);
    Prove.Assume(Valid(p) && InRange(income));
    var updated = p with { Incomes = [income, .. p.Incomes] };
    return Total(updated) >= Total(p);
}

[Prove]
static bool RaisingCutoff(Person[] people, decimal lower, decimal higher)
{
    Prove.Assume(lower <= higher);
    Prove.Assume(people.All(Valid));
    var required = EligibleAt(lower, people);
    var result = EligibleAt(higher, people);
    int i = 0;
    foreach (var person in result)
        if (i < required.Length && ReferenceEquals(person, required[i])) i++;
    return i == required.Length;
}
```

<div class="fs-alt"></div>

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

`amount`, `total` and `eligible` are the code under test. The rest checks it:

| Spec | What it says |
| --- | --- |
| `correctFilter` | `eligible` keeps exactly the right people, in order. |
| `nonnegativeTotal` | A total is never below zero. |
| `boundedTotal` | A total is at most 100,000 per income. |
| `monotoneTotal` | Adding an income never lowers the total. |
| `raisingCutoff` | A higher cutoff loses nobody. [Raising a filter cutoff](#raising-a-filter-cutoff) explains it. |

Both lists can have any length representable by a nonnegative `Int32`.

### Why the specs assume a range

The example assumes each income is between 0 and 100,000 inclusive.
Use a range the application actually guarantees. Removing the assumption
exposes overflow before the comparison, for example with
`[Salary System.Decimal.MaxValue; Freelancer 1m]`. Adding those two amounts
throws, so `total` never returns a number to compare with the cutoff.

### What the filter must preserve

`Prove.IsFilterOf(source, result, predicate)` checks that the result contains
every matching input in order, once per occurrence.

Checking only the result with `List.forall` is weaker. That check would pass if
the implementation always returned `[]`, because an empty list has no wrong
entries. `IsFilterOf` catches that error. It also catches a strict `<`, which
drops someone at exactly 10,000, and a cutoff of 10,001, which admits an extra
person. For the strict `<`, the report ends like this:

```text
people = [{ Name = ""; Incomes = [Freelancer 10000m] }], people[0] Incomes total = 10000m, expected included, actual excluded
```

The spec shares `total` with the implementation, so a mistake in that helper
can affect both sides. The separate `mixedAtLimit` and `mixedAboveLimit`
specs check concrete amounts from both kinds of income independently:

```csharp
[Prove]
static bool MixedAtLimit()
{
    var p = new Person("Ada", [new Salary(7_000m), new Freelancer(3_000m)]);
    return Eligible([p]).Length != 0;
}

[Prove]
static bool MixedAboveLimit()
{
    var p = new Person("Ben", [new Salary(7_000m), new Freelancer(3_000.01m)]);
    return Eligible([p]).Length == 0;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/fsharp/IncomeLists.fs"
[<Prove>]
let mixedAtLimit () =
    let p = { Name = "Ada"; Incomes = [ Salary 7_000m; Freelancer 3_000m ] }
    not (List.isEmpty (eligible [p]))

[<Prove>]
let mixedAboveLimit () =
    let p = { Name = "Ben"; Incomes = [ Salary 7_000m; Freelancer 3_000.01m ] }
    List.isEmpty (eligible [p])
```

You can also check the helper itself with a single record as input, as
`nonnegativeTotal` does. Use a named predicate such as `inRange` so the
optimized `List.forall` loop has a simple body.

### Bounds on individual payments

`nonnegativeTotal` and `boundedTotal` cover empty lists and every
supported length. Only `monotoneTotal` needs room for one more element, which
is why it assumes the length is below `System.Int32.MaxValue`.

`monotoneTotal` compares with `>=`. Adding a valid income can leave the total
unchanged, for example if the new amount is zero.

The new income goes at the front of the list. That changes the starting balance
before the same sequence of additions. Each rounded addition preserves the
ordering of the two balances, so the updated total can't fall behind. Decimal
rounding can still make `total updated` differ from `amount income + total p`,
so don't write the rule as an equation.

### How the prover models totals

You can skip this section unless a check on a total was skipped or you want to
know why it holds for long lists.

First the prover shows that the sum can't overflow. For the optimized loop in
`total`, it uses induction:

1. It checks that the projection, here `amount`, returns the decimal payload of
   either case.
2. It checks that each amount has magnitude (size without the sign) at most
   `C = floor(Decimal.MaxValue / Int32.MaxValue)`.
3. The running total starts at zero. If its magnitude after `k` items is at
   most `k * C`, adding the next amount keeps it within `(k + 1) * C`.

The endpoints are representable whole numbers, so decimal rounding preserves
the bound.

The prover then tries zero and whole-number literals as tighter bounds. It checks each candidate on an arbitrary
element, one that stands for any element, under the assumptions. Here the
resulting interval after `k` elements is `[0, k * 100_000]`. That is enough for
`nonnegativeTotal` and `boundedTotal`.

The same reasoning applies to an optimized
`List.fold (fun sum i -> sum + amount i) 0m incomes`. The `sameOrderedTotal`
spec compares both implementations on the same record.

Changing the freelance case to return `-f` breaks
nonnegativity. A single `Freelancer 1m` is enough to reproduce the failure.

Repeated reads of the same person's immutable list share the same ordered
total.

The bound can admit totals that no input
produces. The prover checks for an actual single-income counterexample before
reporting such a failure and otherwise leaves the claim open.

For a proven inner length of at most eight, the prover can
instead check each addition exactly, including rounding and overflow. If neither
approach applies, it can still refute a claim with up to two incomes.

## Raising a filter cutoff

Suppose a policy change raises the income limit. Everyone who qualified
before should still qualify, in the same order, including repeated entries.
Newly eligible people can appear anywhere in the result.

Use `Prove.IsSubsequenceOf(required, result)` with the old selection first. A
subsequence is what remains when you delete some elements and keep the others in
order. The [`raisingCutoff` spec](../../tests/fsharp/IncomeLists.fs) from the
example above compares the same people under two cutoffs:

```csharp
[Prove]
static bool RaisingCutoff(Person[] people, decimal lower, decimal higher)
{
    Prove.Assume(lower <= higher);
    Prove.Assume(people.All(Valid));
    var required = EligibleAt(lower, people);
    var result = EligibleAt(higher, people);
    int i = 0;
    foreach (var person in result)
        if (i < required.Length && ReferenceEquals(person, required[i])) i++;
    return i == required.Length;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/fsharp/IncomeLists.fs"
[<Prove>]
let raisingCutoff (people: Person list) (lower: decimal) (higher: decimal) =
    Prove.Assume(lower <= higher)
    Prove.Assume(List.forall valid people)
    Prove.IsSubsequenceOf(eligibleAt lower people, eligibleAt higher people)
```

For filters of the same input, the prover checks an arbitrary source
position. If the earlier filter kept that position, the later filter must
keep it too. The same ordered total is used in both comparisons. This
covers every supported list length and includes equal cutoffs.

Replacing `<=` with `<` in the second filter can drop someone earning exactly
10,000 when both cutoffs are 10,000.

Returning everyone would pass this check, because nobody is lost. Use
[`Prove.IsFilterOf`](#checking-an-exact-filter) as well to check who
qualifies under each rule.

### How the comparison works on separate lists

At runtime the helper scans the result from left to right, consuming
each required value at its first match using F# structural equality, which
compares contents.

| Required | Result | Subsequence? |
| --- | --- | --- |
| `[1; 1; 2]` | `[1; 3; 1; 2]` | Yes. The 3 is extra. |
| `[1; 1; 2]` | `[1; 2; 2]` | No. There is only one 1. |

The prover uses the same scan for separately constructed lists when both
underlying lengths are proved to be at most eight. This limit also applies when
a predicate compares string references, since it can distinguish records with
equal field values.

## Checking an exact filter

`Prove.IsFilterOf` asks whether a result is exactly what a filter should
return. Use the [F# annotations](../../annotations/Prove.fs) from this checkout.
Supply a pure predicate, one that only computes an answer, and state the rule
independently of the filter under test. For example, two filters can implement a
single rule:

```csharp
[Prove]
static bool CombinedFilters(int[] xs, int limit)
{
    var result = xs.Where(x => x > 0).Where(x => x < limit);
    return result.SequenceEqual(xs.Where(x => x > 0 && x < limit));
}
```

<div class="fs-alt"></div>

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

### Which lists you can compare

| How the result was built | What the prover does |
| --- | --- |
| From the same source through `List.filter`, with predicates that give equal answers for equal values | Compares the two selection decisions at each original position. This works at every supported length, including when the source is itself filtered. |
| Independently built lists, reversals and concatenations | Can compare the retained elements by position when both underlying lengths are proved to be at most eight. |
| Longer lists without a common source | The comparison can be skipped. |

See the [filter tests](../../tests/fsharp/FilterChecks.fs).

## Comparing a list before and after a map

Try [the salary update guide](../how-to/check-raise.md) to see which
checks catch a missing raise and which ones still pass.

A payroll change adds 100 to each salary and leaves freelance income
unchanged. A useful first check is that no person's total decreases.
`List.map` preserves positions, so `List.forall2` can compare each
original record with its update.

```csharp
abstract record Income(decimal Amount);
sealed record Freelancer(decimal Fee) : Income(Fee);
sealed record Salary(decimal Pay) : Income(Pay);
sealed record Person(string Name, Income[] Incomes);

static decimal Total(Person p) => p.Incomes.Sum(i => i.Amount);
static bool InRange(Income i) => i.Amount >= 0m && i.Amount <= 100_000m;
static bool Valid(Person p) => p.Incomes.All(InRange);

static Income RaiseSalary(Income income) =>
    income is Salary s ? new Salary(s.Pay + 100m) : income;

static Person IncreaseSalary(Person p) =>
    p with { Incomes = p.Incomes.Select(RaiseSalary).ToArray() };

[Prove]
static bool SalaryIncrease(Person[] people)
{
    Prove.Assume(people.All(Valid));
    var updated = people.Select(IncreaseSalary).ToArray();
    return updated.Length == people.Length &&
        people.Zip(updated, (a, b) => Total(b) >= Total(a)).All(ok => ok);
}
```

<div class="fs-alt"></div>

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

Both lists can have any supported length. A person with no salaries can have
exactly the same total, so the comparison uses `>=`.

The proof looks at one arbitrary income position and checks the update there,
including overflow. Starting at zero, the updated running total stays at least
as large as the original after each corresponding pair of additions. Decimal
rounding preserves that order.

### What makes it fail

- Changing `pay + 100m` to `pay - 100m` fails for one person with
  `[Salary 1m]`.
- Removing the range assumption exposes overflow at
  `Salary System.Decimal.MaxValue`. Mapping is eager, so even a check
  of the updated list's length has to account for that exception.

### Check the amount as well

`salaryIncrease` alone would accept an update that did nothing. Use a
separate example like `mixedRaise` to check the actual increase:

```csharp
[Prove]
static bool MixedRaise()
{
    var p = new Person("Ada", [new Salary(9_900m), new Freelancer(100m)]);
    var q = new Person("Ben", []);
    Person[] people = [p, q];
    var updated = people.Select(IncreaseSalary).ToArray();
    return Total(updated[0]) == 10_100m && updated.Length == people.Length &&
        people.Zip(updated, (a, b) => Total(b) >= Total(a)).All(ok => ok);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/fsharp/IncomeLists.fs"
[<Prove>]
let mixedRaise () =
    let p = { Name = "Ada"; Incomes = [Salary 9_900m; Freelancer 100m] }
    let q = { Name = "Ben"; Incomes = [] }
    let updated = List.map increaseSalary [p; q]
    total updated.Head = 10_100m &&
        List.forall2 (fun before after -> total after >= total before) [p; q] updated
```

Ada starts at 10,000. Only the salary gets the raise, so the new total is
10,100. The [income examples](../../tests/fsharp/IncomeLists.fs) also check
names, the eligibility cutoff and a cap applied twice.

### Rules for `List.forall2`

For other [pairwise checks](../../tests/fsharp/FilterChecks.fs), use a
read-only function and pass the lists in the order the predicate expects.

- It stops at the first false pair.
- It throws for unequal lengths if it reaches the end of just one list.
- Two empty lists pass.
