# Prove a loop

Does a loop clear every slot of a buffer, or can it miss the last one? A test
answers that for the lengths you try. This page shows how to prove it for any
length, how to read a failure, and which loops the prover can handle without
your help.

For optimized C# loops that [count matching elements](#counting-matching-elements),
[search a dictionary](#dictionary-lookups-in-a-loop) or
[merge or compact sorted arrays](#merging-and-compacting-sorted-arrays),
try a separate spec first. The prover can often work out what stays true
on each iteration and check it against the loop.

For other loops, you can state those facts in the loop body. To start
with a broken loop and fix it, follow
[Prove a loop for every length](../how-to/prove-a-loop.md).

## Annotate a simple loop

This loop sets every element of an array to zero:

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

`Contract.ForAll(0, a.Length, k => a[k] == 0)` means "for every index `k` from 0
up to, but not including, `a.Length`, the element `a[k]` is zero." The
[array page](arrays.md#quantifiers) covers it in more depth.

Two kinds of line are new:

- `Prove.Invariant` states a fact that is true **every time the loop condition is
  about to be tested**. Such a fact is called a **loop invariant**.
- `Prove.Decreases` names a whole number that gets smaller with each iteration.
  It's called the **measure**, and it shows that the loop ends.

Put them first in the body of a `while` or `for` loop, in C# or F#. Write one or
more invariants, followed by the measure. Although they sit inside the body, the
invariants describe the state before the condition is tested, even for an empty
array whose body never runs.

### Follow one array through the loop

Take the array `[7, 8, 9]`. Each row shows the moment just before `i < a.Length`
is tested:

| `i` | Array | Second invariant: the first `i` elements are zero | Measure |
| --- | --- | --- | --- |
| 0 | `[7, 8, 9]` | True, because there are no elements to check yet | 3 |
| 1 | `[0, 8, 9]` | `a[0]` is zero | 2 |
| 2 | `[0, 0, 9]` | `a[0]` and `a[1]` are zero | 1 |
| 3 | `[0, 0, 0]` | All three are zero | 0 |

In the last row the condition `3 < 3` is false and the loop ends. That is why the
first invariant allows `i == a.Length`: the loop exits with that value. The second
invariant now covers the whole array, which is what `Ensures` promises.

### Why this covers every length

The prover doesn't run the loop three times or three thousand times. It uses
**induction**: show that the invariants hold at the start, then show that one more
iteration can't break them. If both are true, they hold after any number of
iterations.

### Run the examples

You need a clone of the repository, the .NET 10 SDK and the Z3 solver. See
[Run from source](../cli.md#run-from-source). From the repository root:

```sh
dotnet build tests/csharp -c Release
dotnet run -c Release --project src/DotNetProve -- \
  tests/csharp/bin/Release/net10.0/Specs.dll --only ClearLoop
```

`--only ClearLoop` checks the method with that name and leaves out the rest.
Times will vary.

```text
ok   ClearLoop (nint 64): proved [393 ms]
```

You can run the other examples from `tests/csharp` on this page the same way.
Those marked `ProveFails` print `ok` followed by `fails, as it must`, because a
failure is the expected result.

## What must hold after one iteration?

The prover makes four checks. Each has its own message when it fails:

| The check | Message when it fails |
| --- | --- |
| The invariants hold when the loop is first reached. | `loop invariant fails on entry` |
| After any iteration that starts with the invariants true, they're true again. | `loop invariant is not preserved` |
| When the condition holds, the measure is zero or more. | `negative loop measure` |
| Each iteration makes the measure strictly smaller. | `loop measure does not decrease` |

For the last three, the prover considers an arbitrary state in which the
invariants hold. It knows nothing else about how the loop got there, apart from
the [facts it works out itself](#what-the-prover-remembers-between-iterations).
The checks apply to every path back to the condition, including `continue`.

The measure is a signed 64-bit integer. If you leave it out, the check is skipped
with `a loop invariant without Prove.Decreases`.

The code after the loop can use what is known at the exit it came from:

- When the condition became false, the invariants hold and the condition doesn't.
- After a `break` or `return`, the facts are those of the path that led there.

### When an invariant is too weak

A correct loop can still fail its check. This one counts to `n`, but its
invariant says nothing about `total`:

```csharp
[ProveFails("returns false")]
static bool WeakInvariant(int n)
{
    Prove.Assume(n == 5);
    int i = 0, total = 0;
    while (i < n)
    {
        Prove.Invariant(i >= 0 && i <= n);
        Prove.Decreases((long)n - i);
        total++;
        i++;
    }
    return total == n;
}
```

```text
returns false at LoopExits::WeakInvariant when n = 5 (0x5),
loop IL_0034 local 1 = -6 (under invariant), loop IL_0034 local 0 = 5 (under invariant)
```

The report refers to local variables by number. Here `local 0` is `i` and
`local 1` is `total`. It says that the loop could end with `i = 5` and
`total = -6`. The real program never does that. But the prover knows only what
the invariant says, and the invariant allows any `total`.

So a failure marked `under invariant` can describe a state that never occurs,
allowed only because an invariant is too weak. The fix is to say how `total`
relates to `i`. The spec `Lockstep` has the same loop with one more line. It's
proved, for every `n` from zero up:

```csharp
Prove.Invariant(0 <= i && i <= n);
Prove.Invariant(total == i);
```

Compare `WeakInvariant` and `Lockstep` in the [C# tests](../../tests/csharp/Loops.cs).

If a report says `memory (under invariant)`, look at the array or object contents
with care. The contents shown are the original inputs. The loop may see different
contents, as long as its invariants allow them.

## F# loop annotations

The F# example above uses `while`. You can also annotate loops over inclusive
integer ranges, with `to` and `downto`. This example counts the iterations,
including the case where `n` is zero:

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

Take `n = 3`. The body runs with `i` equal to 3, 2 and 1, and `total` starts each
iteration at 0, 1 and 2. Each time, `total = n - i`.

Notice that the invariant says `1 <= i`, with no room for `i = 0`. That depends on
how F# compiles the loop, and there are two forms:

| Form | When the invariants must hold |
| --- | --- |
| F# emits a separate check for an empty range and a final equality test, as in the example above. | At each entry to the body. An empty range skips the body. |
| F# emits a test before each iteration, as in the C# example. Optimized ranges such as `for i in 0 .. a.Length - 1 do` can use this form. | Before each test, including the last one. Include the exit index in the invariant, as in `i <= a.Length`. |

In the first form, the last iteration can exit even if the index wraps around at
an integer limit, such as a range that ends at `Int32.MaxValue`.

The [F# tests](../../tests/fsharp/Loops.fs) include these ranges and the array
proof with a mutable index.

## Nested loops

Give each loop its own invariant and measure. This example counts every cell in a
rectangle, for any two `int` dimensions that aren't negative, including zero rows
or columns. The counters are 64-bit so that they can hold the product.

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

Take 2 rows and 3 columns:

- **The outer invariant** counts completed rows. When `i` is 1, one row is done
  and `count` is `1 * 3 = 3`.
- **The inner invariant** adds the columns already visited in the current row. In
  C# the column index counts up from zero, so `j` columns are complete. With
  `i = 1` and `j = 2`, `count` is `3 + 2 = 5`.
- **In F#** the inner loop counts down from `cols`, so `cols - j` columns are
  complete. With `i = 1` and `j = 1`, `count` is `3 + 3 - 1 = 5`.

When the inner loop finishes, `count` covers one more row. Advancing `i` then makes
the outer invariant true again. Each loop proves separately that it ends.

The [C#](../../tests/csharp/NestedLoops.cs) and [F#](../../tests/fsharp/NestedLoops.fs)
tests also prove a nested array update with `Contract.ForAll` at both levels.

Some rules for nested loops:

- An outer loop must account for the variables its inner loops assign. If an inner
  loop changes `count`, the outer invariant has to say what is known about `count`.
- A write must satisfy every enclosing `Prove.Modifies` declaration.
  [`Prove.Modifies`](arrays.md#array-frame-conditions) limits which array elements
  a loop may write.
- An inner `break` continues in the enclosing body. A `return` leaves the method.
- Annotate every loop inside an annotated loop. If an inner loop has no
  annotations, the proof is skipped.

If none of the loops is annotated, the prover works through the iterations one at a
time instead. This is called **unrolling**, and its usual limit still applies.

### Swapping elements inside a loop

You can swap two array elements inside an annotated loop with
`(a[i], a[j]) = (a[j], a[i]);`. The [in-place quicksort](../../tests/csharp/QuickSort.cs)
does this:

```csharp
if (a[j] <= pivot)
{
    (a[i], a[j]) = (a[j], a[i]);
    i++;
}
```

Both indices must be in bounds, and both writes must satisfy the loop's
`Prove.Modifies` declaration.

The compiler may use a temporary reference (a `ref` to an array element) for the
swap. Each read of that reference must follow an assignment to it in the same basic
block, which is a run of compiled instructions with no jumps into or out of the
middle. Carrying a reference from one iteration to the next can still cause a
skipped proof.

## What the prover remembers between iterations

Writing an invariant for every variable would be tedious. The prover keeps some
facts without being told, and forgets others. This section says which.

- **Local variables and arguments that the loop assigns.** The prover forgets their
  values. For numbers, Booleans and similar values up to 64 bits, it then considers
  every value the invariants allow. That is how `total` became -6 in
  `WeakInvariant`.
- **References that the loop leaves alone.** They still refer to the same object.
  See [shared references](#shared-references-in-loops).
- **Object fields.** For a loop with no inner loop, the prover can often work out
  which fields may change, including writes made by helpers such as `applyCredit`
  below. The other fields keep their values. Each helper must be called directly, so
  that it's clear which method runs: not through an interface or a delegate, and not
  through a virtual method that a subclass could override. A helper can call further
  helpers in the same way, as `applyCredit` calls `add`.
- **Memory it can't account for.** If the prover can't tell where every write goes,
  it forgets all writable memory each time the condition is reached. This can happen
  when it doesn't know which object is written, when the method takes an address, or
  when loops are nested.

When memory is forgotten, state what you need about the writable part as an
invariant. For arrays, you can also use
[`Prove.Modifies`](arrays.md#array-frame-conditions) to limit the range that may be
written. Everything outside the range keeps its value.

### Fields that stay the same

In this example, one `let` selects an account before the loop, and each iteration
calls `applyCredit`. The helper adds a credit to the account only if the customer is
active:

```fsharp no-check reason="Excerpt from tests/immutability-fsharp/Effects.fs"
let applyCredit (customer: Customer) (ledger: Account) =
    Contract.Ensures(Contract.Result<bool>())
    if customer.Active then add customer.Credit ledger
    true
```

```fsharp no-check reason="Excerpt from tests/immutability-fsharp/Effects.fs"
[<Prove>]
let repeatCredit (customer: Customer) (left: Account) (right: Account) pickLeft n =
    Prove.Assume(n >= 0)
    let selected = if pickLeft then left else right
    let other = if pickLeft then right else left
    let tag, balance, active = selected.Tag, selected.Balance, customer.Active
    let untouched = other.Balance
    let mutable i = 0
    while i < n do
        Prove.Invariant(0 <= i && i <= n)
        Prove.Decreases(int64 n - int64 i)
        applyCredit customer selected |> ignore
        i <- i + 1
    selected.Tag = tag &&
    (active || selected.Balance = balance) &&
    (obj.ReferenceEquals(left, right) || other.Balance = untouched)
```

The only invariant you see is about the counter `i`. The prover works out the rest
and proves [`repeatCredit`](../../tests/immutability-fsharp/Effects.fs):

- The selected account keeps its tag, because nothing in the loop writes a tag.
- The other account keeps its balance, provided it's a different object.
- If the customer is inactive, the selected balance doesn't change either. This
  works because the loop never changes `customer.Active`.

## Conditional writes

The last point needs care. A condition can rule out a write in every iteration only
if the loop can't change the condition. Here it does:

```fsharp no-check reason="Excerpt from tests/immutability-fsharp/Effects.fs"
[<ProveFails("returns false")>]
let repeatActivation () =
    let customer = { Active = false; Credit = 1 }
    let account = { Balance = 0; Tag = 1 }
    let mutable i = 0
    while i < 2 do
        Prove.Invariant(0 <= i && i <= 2)
        Prove.Decreases(2L - int64 i)
        applyCredit customer account |> ignore
        customer.Active <- true
        i <- i + 1
    account.Balance = 0
```

In the first iteration the customer is inactive, so the balance stays at 0. Then
the customer becomes active, and the second iteration changes the balance to 1.

The change can be harder to see when two parameters refer to the same object:

```csharp
[ProveFails("returns false")]
static bool LoopGuardAlias(Account check, Account owner)
{
    Prove.Assume(check.Tag == 0);
    int before = check.Balance;
    for (int i = 0; i < 2; i++)
    {
        Prove.Invariant(0 <= i && i <= 2);
        Prove.Decreases(2L - i);
        if (check.Tag != 0) check.Balance = before + 1;
        owner.Tag = 1;
    }
    return check.Balance == before;
}
```

If a caller passes the same account twice, `owner.Tag = 1` also changes
`check.Tag`. The second iteration then writes the balance. The report points this
out with `(when owner is check)`. See
[`LoopGuardAlias`](../../tests/immutability/Effects.cs).

## Shared references in loops

Two variables that refer to the same object are called **aliases**. A write through
one is visible through the other. When a loop updates objects, the prover has to
know which object each variable refers to.

**A reference chosen before the loop** keeps referring to the same object in every
iteration, as long as the method doesn't reassign the variable.

**A reference chosen inside the body** can be a different object in each iteration.
This loop picks a ledger depending on whether `i` is even or odd, then checks that a
write through `selected` is visible through `alias`:

```fsharp no-check reason="Excerpt from tests/immutability-fsharp/Bindings.fs"
[<Prove>]
let perIteration (left: Ledger) (right: Ledger) n =
    Prove.Assume(n >= 0)
    let mutable i = 0
    while i < n do
        Prove.Invariant(0 <= i && i <= n)
        Prove.Decreases(int64 n - int64 i)
        let selected = if i % 2 = 0 then left else right
        let alias = selected
        selected.Posted <- i
        if i > 0 then Contract.Assert(alias.Posted = i)
        i <- i + 1
    i = n
```

The full examples are in [F#](../../tests/immutability-fsharp/Bindings.fs) and
[C#](../../tests/immutability/Frames.cs).

For a reference chosen inside the body, the prover looks at the compiled code and
needs all of the following:

- The body stores to the local in exactly one place.
- On every path through the iteration, each read comes after that store.
- Nothing takes the address of the local.
- Nothing reads the local after the loop.

Reassigning a reference and carrying it into the next iteration is unsupported.

## Dictionary lookups in a loop

This section and the next describe C# loops that need no annotations. The prover
recognizes their shape, works out the invariants and the measure, and checks them as
it would check yours.

The first is the Two Sum puzzle: find two positions in an array whose values add up
to a target. The loop in [Two Sum](../../tests/csharp/TwoSum.cs) is ordinary C#:

```csharp
var seen = new Dictionary<int, int>();
for (int j = 0; j < nums.Length; j++)
{
    if (seen.TryGetValue(target - nums[j], out int i))
        return new[] { i, j };
    seen[nums[j]] = j;
}
```

For `[2, 7, 11, 15]` with target 9, the loop stores that value 2 is at position 0.
Then it reaches 7, looks up `9 - 7 = 2`, finds position 0 and returns `[0, 1]`.

The spec, `FindsPair`, says that if a pair exists, the search finds a valid one. The
positions `p` and `q` stand for a pair that exists. The search itself receives only
the array and the target.

```csharp
[Prove, NoThrow, NoOverflow]
static bool FindsPair(int[] nums, int target, int p, int q)
{
    Prove.Assume(nums != null && nums.Length >= 2 && nums.Length <= 10000);
    Prove.Assume(-1_000_000_000 <= target && target <= 1_000_000_000);
    Prove.Assume(Contract.ForAll(0, nums.Length, t => -1_000_000_000 <= nums[t] && nums[t] <= 1_000_000_000));
    Prove.Assume(0 <= p && p < q && q < nums.Length);
    Prove.Assume((long)nums[p] + nums[q] == target);

    // The caller's array is read-only. The local dictionary can change.
    Prove.Modifies(nums, 0, 0);
    int[] pair = new TwoSumSolution().TwoSum(nums, target);
    return pair.Length == 2 && 0 <= pair[0] && pair[0] < pair[1] &&
        pair[1] < nums.Length && (long)nums[pair[0]] + nums[pair[1]] == target;
}
```

`NoThrow` also checks that no exception escapes, and `NoOverflow` that no integer
arithmetic wraps around. `Prove.Modifies(nums, 0, 0)` allows no writes to the input
array. The dictionary is created inside the method, so the method may update it.

### What the prover works out

It finds limits on `j` and `seen.Count`, and checks that `nums.Length - j`
decreases. It also checks three facts about the search:

- Every value already visited is in the dictionary.
- No two different positions already visited form a pair. The word "different"
  matters because a value can be half the target: with target 6, seeing the first 3
  is fine.
- For any position still to come, a successful lookup gives an earlier position with
  the right value.

These facts are checked like any other invariant: on entry, and after one iteration
from an arbitrary state where they hold. The prover then checks the actual `return`
expression against the spec. If you change it to `new[] { j, j }`, the check fails.
For the array above, that code would return `[1, 1]` instead of `[0, 1]`.

### Which dictionary loops are recognized

The prover recognizes optimized C# loops that meet all of these conditions:

- The loop scans an `int[]` parameter from zero to its length, one step at a time.
- It records `seen[nums[j]] = j` in a local `Dictionary<int, int>` that starts empty.
- If it calls `TryGetValue`, the call comes before the store, and a hit returns from
  the method. The call is optional.
- The lookup key is `nums[j]`, `target - nums[j]` or `target ^ nums[j]`, where
  `target` is an `int` parameter.

Other forms can fall back to ordinary execution, where the prover works through the
iterations. If the method has explicit loop annotations, they take precedence.

See [dictionary operations](../reference/collections.md#dictionaries-maps-and-sets)
for the supported reads and the assumptions about comparers.

### Limits on the dictionary's count

Some loops only record positions and never look anything up. For those, the prover
checks that the loop writes only to the dictionary. What it can say about `Count`
depends on the input:

- If all input values are equal, it can prove that `Count` is zero before the first
  store and one after that.
- For other inputs, the limits it works out can allow counts that no real run
  produces.
- For small arrays of known length that fit the execution budget, it keeps the exact
  keys and counts.

When a possible failure depends on a dictionary state the prover worked out itself,
it tries a short execution from the start of the loop. If that doesn't confirm the
failure, the check stays inconclusive.

## Merging and compacting sorted arrays

The prover also recognizes two loops over sorted arrays. Leave the loop as it is, and
put the preconditions and the required result in a separate spec. A `Contract.ForAll`
in the spec about the first part of an input can suggest an invariant to the prover.

A suggested invariant is only a candidate. The prover checks it on entry and after
one iteration from an arbitrary state where it holds. It also checks where every
store writes and proves that the remaining work decreases. If a candidate can't be
proved, the check stays unresolved.

### Backward merge

The method in [MergeSortedArray.cs](../../tests/csharp/MergeSortedArray.cs) merges
the sorted array `nums2` into `nums1`, which has free space at its end. It fills
`nums1` from the back:

```csharp
static void Merge(int[] nums1, int m, int[] nums2, int n)
{
    int i = m, j = n;
    while (j > 0)
    {
        int dest = i + j - 1;
        if (i > 0 && nums1[i - 1] > nums2[j - 1])
            nums1[dest] = nums1[--i];
        else
            nums1[dest] = nums2[--j];
    }
}
```

The two positions `i` and `j` start at the lengths of the sorted inputs. While `j`
is positive, the loop writes the larger remaining element at `i + j - 1` and moves
one position back. The prover checks two facts:

- The part already filled, at the end of the array, is sorted.
- Neither remaining input ends with a value above the first value in that part.

If both arguments refer to the same array, the length requirements imply that the
first input is empty. The prover then checks that the shared array stays unchanged.

A sorted result isn't enough. For inputs `[1]` and `[2]`, the wrong result `[2, 2]` is
sorted too. The spec `MergePreservesRanks` checks that each value appears the right
number of times. It does so by picking an arbitrary cutoff `x`:

- In a sorted input, the values at or below `x` all come first. Call their numbers `a`
  in the first input and `b` in the second.
- The spec requires exactly the first `a + b` output positions to be at or below `x`.

For the inputs `[1]` and `[2]` with cutoff 1, `a` is 1 and `b` is 0, so exactly one
output value must be at or below 1. `[1, 2]` passes, and `[2, 2]` doesn't. Because
this holds for every cutoff, it determines the number of copies of every value. The
prover checks this property on the part already filled as the loop runs.

### Sorted array compaction

The method in [RemoveDuplicates.cs](../../tests/csharp/RemoveDuplicates.cs) moves the
distinct values of a sorted array to the front and returns how many there are:

```csharp
static int RemoveDuplicates(int[] nums)
{
    int k = 1;
    for (int i = 1; i < nums.Length; i++)
    {
        if (nums[i] != nums[k - 1])
            nums[k++] = nums[i];
    }
    return k;
}
```

The read position `i` and the write position `k` both start at one. The loop copies
each new value to the next output position. For `[1, 1, 2]` it returns 2 and leaves
`[1, 2, 2]`. The first two elements are the result. What remains after them is
unrestricted.

The prover checks that the output so far is strictly increasing, relates it to the
input already read, and checks that the elements still to be read stay intact.

The spec `DistinctPrefix` picks an arbitrary integer and compares whether it occurs in
the array before the call and in the result after it. If the result is strictly
increasing and contains the same values as the input, its length can only be the
number of distinct values.

### Which array loops are recognized

These patterns need optimized C# with:

- `int[]` parameters
- positions held in plain numeric variables
- direct array accesses

The prover matches the compiled instructions of the loop and of the predicates (the
true-or-false conditions). Equivalent code that branches in a different way can need
explicit annotations.

## Counting matching elements

How many readings exceed a limit? Keep the loop in the implementation and
write the rule separately with LINQ.

```csharp
#nullable enable
using System.Linq;

static class CountScans
{
    static int CountAbove(int[] a, int limit)
    {
        int count = 0;
        foreach (var x in a)
            if (x > limit) count++;
        return count;
    }

    [Prove, NoThrow, NoOverflow]
    static bool CountsExactly(int[] a, int limit) =>
        CountAbove(a, limit) == a.Count(x => x > limit);
}
```

[Run the example](#run-the-examples) with `--only CountsExactly` in Release.
The non-null `int[]` can have any length, including zero. The limit and
every reading can be any `int`. For `[8, 5, 9]` and a limit of 5, the
count goes from 0 to 1, stays at 1, then reaches 2.

The prover checks that the cursor and count start at zero. For an
arbitrary step it checks that the cursor advances by one and the count
increases by one exactly when the element matches. The count stays
between zero and the number of elements already visited, so the next
increment fits in an `int`. At the end, the prover can equate the result
with the LINQ count if both tests agree at every index.

Change only the loop comparison to `>=`. A single reading equal to the
limit now gives 1 where the spec expects 0. The
[regression tests](../../tests/csharp/CountScans.cs) include this mistake
in `IncludesTies` and a checked increment in `CountsEven`.

This works for optimized, read-only forward scans of an `int[]` with
one conditional increment, including simple `for` loops. Extra updates
or different control flow can require explicit invariants. See also the
[limits on numeric aggregates](../reference/arrays-and-spans.md#empty-inputs).

## Read-only array searches

For optimized C# code, try a separate Boolean spec before adding loop
annotations. For example, suppose `Minimum` returns the first index of a
minimum value, or `-1` for an empty array. This spec covers ties and every
non-null input length.

```csharp
[Prove, NoThrow, NoOverflow]
static bool EarliestMinimum(int[] a)
{
    int i = Minimum(a);
    if (a.Length == 0) return i == -1;
    return i >= 0 && i < a.Length &&
        Contract.ForAll(0, a.Length, k => k < i ? a[i] < a[k] : a[i] <= a[k]);
}
```

The [complete example](../../tests/csharp/OrderedScans.cs) enables nullable
reference types. The prover infers which comparison wins a tie from the
branch that updates the selected index. Changing `>` to `>=` in that update
would select the second index for `[1, 1]`.

For a single read-only loop over non-null `int[]` inputs, the prover first
checks whether the current path bounds the array length below the loop
visit limit. If it can establish that bound, for example from
`Prove.UpTo(a.Length, 4)` or `Prove.Assume(a.Length <= 4)`, it executes
the loop directly. This preserves counters and other local state.
For a symbolic length without such a bound, it tries the following
invariants.

| Loop | Candidate facts |
| --- | --- |
| A forward scan stops when an element test fails | Every element in the processed prefix passed that test. |
| A backward scan starts at the last element | Every element after the cursor passed the test. |
| One cursor compares two arrays, counting from either end of each | The cursor fits both lengths and every earlier comparison held. Each reverse index uses its own array length. |
| Two cursors advance from opposite ends | The right index is the last index minus the left index. All earlier pairs passed the comparison. |
| A cursor starts at one and tests adjacent elements until an early return | All preceding pairs passed the test. |
| A cursor checks both neighbors of each interior element | At every earlier interior index, at least one comparison ruled out the early return. |
| A cursor starts at one and compares each element with a selection | The selection belongs to the processed prefix and beats every other element under the tie rule. |
| Two indices shrink an interval using adjacent comparisons | The comparisons just outside the interval hold in opposite directions, except at the array boundaries. |
| Two indices shrink an interval by comparing an element with an integer argument or its own index | The predicate holds before the low index and fails from the high index onward. |

For the last pattern, use a quantified input condition when justified,
such as nondecreasing order in the [lower bound spec](../../examples/algorithms/Validation/Proof.cs).
The prover checks the predicate at each nonempty boundary and proves the
step from one element to its neighbor. A quantified condition alone does
not establish that step.

For example, if the integer elements increase strictly, then
`a[i] > i` implies `a[i + 1] > i + 1` wherever both indices exist.
The [partition example](../../tests/csharp/PredicateReads.cs) uses this
fact to find the first element greater than its index. It returns the
array length if no such element exists.

The [scan examples](../../tests/csharp/ScanPredicates.cs) use an early
return or a comparison in the loop test. A backward search for the last
element below a limit needs no ordering assumption. If the result is
`k`, every position from `k + 1` to the end must be at least the limit.
When `k == -1` this covers the entire array. The same inference handles
a constant bit mask in a `foreach` test and comparisons between two
arrays, including when both references denote the same array.

For adjacent elements, the loop can combine `a[i - 1]` and `a[i]` with
bitwise AND, OR or XOR and compare the result with an integer constant.
For example, `(a[i - 1] ^ a[i]) < 0` says the signs differ. The
[alternating signs spec](../../examples/algorithms/Transfer/Proof.cs)
expresses this independently with `(a[i - 1] < 0) != (a[i] < 0)`.
The inferred invariant covers pairs ending at indices from one through
`i - 1`. Empty and singleton arrays have no pairs. The
[ordered scan tests](../../tests/csharp/OrderedScans.cs) also exercise
reversed operands, nonzero constants and unsigned comparisons.

The compiled loop must have one back edge. Only integer locals may change.
The body can use forward branches, arithmetic, array reads and returns.
Calls, stores to the array and address-taken locals fall outside
this inference. The prover checks the original loop body, including
bounds, progress and preservation of the proposed facts. An inconclusive
induction leaves the check open. For a possible failure under an inferred
invariant, the prover tries a short execution from entry. This can confirm
a counterexample but cannot prove correctness. A failure on a separate
branch that uses none of the inferred loop state needs no such retry.

### Nested searches over pairs

For optimized C# over non-null `int[]` inputs, the prover can also infer
facts for two nested read-only loops with an early return. The inner
loop compares the current element with either every earlier element of
the same array or every element of another array. The latter includes
nested `foreach` loops and allows both inputs to refer to one array.

The [inversion example](../../tests/csharp/PairScans.cs) returns true if
an element is smaller than an earlier one. Its implementation visits
each later index `i` first and scans `0 <= j < i`. Its spec chooses the
earlier index first.

```csharp
Contract.Exists(0, a.Length, j =>
    Contract.Exists(j + 1, a.Length, i => a[j] > a[i]))
```

At the outer loop head, every completed row passed the comparison that
continues the search. At the inner loop head, the same fact holds for
the visited part of the current row. The prover checks both facts and
progress in both loops. Empty and singleton arrays have no inversions.

To compare these facts with the spec, the solver tries index pairs in
both orders. A matching column can depend on its row. This first pass
can prove an obligation, but any proposed counterexample still needs
confirmation with the original predicates. An unresolved obligation
leaves the claim open.

### Minimum and maximum window sums

The prover can infer facts for a read-only C# scan that computes the
minimum or maximum sum of consecutive elements of a non-null `int[]`.
Use a constant width from one through eight, a `long` accumulator and
a `long` result. This limit applies to the inner loop. The array length
can remain symbolic.

The [minimum example](../../tests/csharp/WindowScans.cs) sums pairs
at positions `i` and `i + 1`. For an array shorter than two elements,
the result is the initial value `long.MaxValue`. Otherwise, two checks
describe the result `r` using the last index of each pair.

```csharp
Contract.ForAll(1, a.Length, k => (long)a[k - 1] + a[k] >= r) &&
Contract.Exists(1, a.Length, k => (long)a[k - 1] + a[k] == r)
```

The first predicate excludes any smaller sum. The second requires
an actual pair with that sum. The cast widens the addition before it
can overflow an `int`.

In optimized code, the outer loop advances over window starts. The
inner loop starts at zero, increments by one and stops at the fixed
width. The prover executes the inner loop directly and checks the
extremum over completed windows by induction. It checks the last
window separately from the earlier ones. Either the previous winning
window or the new one can supply the required equality, including ties.

### Short array counterexamples

When unrolling a C# loop reaches its first pruning checkpoint and the
path is still feasible, the prover can try the same Boolean spec from
entry with arrays of at most three elements. It can also try this before
checking a window sum or retrying a possible false return from an
inferred scan with the full quantified predicates.
This search applies to
static specs taking `int[]` and optional `int` parameters. It preserves
the current alias assignment, native integer width and input conditions.
Explicitly bounded `Prove.UpTo` scans keep their ordinary execution.

The search can report a false return or a reachable repeating state.
If an inferred measure fails to decrease, the prover can start this
search to check whether the suspected stall is reachable. For example,
a loop starting at `i = 0` with `while (i < a.Length && a[i] == 7) i += 0;`
enters its body twice in exactly the same state on `[7]`. Every later
iteration makes the same decision. The report says
`repeats a loop state without progress`. The `--replay` option skips
this finding to avoid executing an infinite loop.

This check applies to deterministic, read-only scans with one back edge.
It requires an empty evaluation stack, unchanged memory and equal values
for every local written by the loop on two consecutive visits to the
same body entry. Only writes to `int` locals are supported. A stationary
cursor can coexist with a [changing exit counter](../../tests/csharp/ScanCycles.cs).
A failed inferred measure, a visit limit or a timeout alone cannot
establish nontermination.

Passing the short cases cannot establish the original property.
If the search finds no witness or uses
its one-second allowance, execution continues from the original state
with the remaining run budget. The [regression cases](../../tests/csharp/ScanPredicates.cs)
include a failure that occurs only at length 16 and a spec whose input
conditions exclude all short arrays.

## Compiler settings and limits

Prefer Release builds. The prover also recognizes a C# Debug loop when the compiler
stores the loop condition in a Boolean local and uses it only for the branch that
follows immediately, back to the body.

Keep conditions and annotations read-only. A condition such as `i++ < n` changes
program state, so the loop is skipped. The arguments you pass to `Prove.Invariant`
and the other `Prove` markers can still be evaluated at run time.

These checks apply to loops in sequence and to nested loops.

The prover skips:

- a method that has a switch as well as an annotated loop
- a loop that assigns directly to closure fields, meaning variables captured by a
  lambda
