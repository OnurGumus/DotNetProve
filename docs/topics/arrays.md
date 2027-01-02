# Check every element of an array

Is every amount in this array within the limit? Is the array sorted? Did the
method leave the rest of the array alone? This page shows how to ask such
questions about arrays of any length, in C# and F#.

| Your question | What to use |
| --- | --- |
| Does every element, or at least one, meet a rule? | [`All` and `Any`](#array-predicates), or `Array.forall` and `Array.exists` in F# |
| Does a rule hold at every index? This lets you compare an element with its neighbor, or with its old value. | [`Contract.ForAll` and `Contract.Exists`](#quantifiers) |
| Which elements may a method or loop change? | [`Prove.Modifies`](#array-frame-conditions) |
| Does a `byte[]` still hold the same values after they're moved around? | [`Prove.EnsuresPermutation`](#permutations-of-byte-arrays) |

To add up an array, see [totals and running sums](totals.md).

## Array predicates

A **predicate** is a function that answers true or false. You can use the ordinary
library calls that take one: `All` and `Any` in C#, and `Array.forall` and
`Array.exists` in F#. They work on an array of numbers or records of any length.

For example, an order passes a credit check exactly when no line exceeds the limit:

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

The last line has the form "not A, or B", which reads as "if A, then B." So the spec
says: if every amount passes the check, then the amount at index `i` is within the
limit.

Take `amounts = [30, 80]` and `limit = 50`. The check fails for 80, so A is false
and the spec is true without looking at B. With `limit = 100` both amounts pass, and
`amounts[i]` is at most 100 whether `i` is 0 or 1. The prover shows this for every
array, every limit and every valid index.

The assumption selects a valid index. There is no null check because
[nullable checking](../reference/types-and-nullability.md#nullable-annotations) is
enabled, and `int[]` then already requires a non-null array in both languages.

The [C#](../../tests/csharp/ArrayPredicates.cs) and
[F#](../../tests/fsharp/ArrayPredicates.fs) tests also use decimal amounts.

### Run the examples

You need a clone of the repository, the .NET 10 SDK and the Z3 solver. See
[Run from source](../cli.md#run-from-source). From the repository root:

```sh
dotnet build tests/csharp -c Release
dotnet run -c Release --project src/DotNetProve -- \
  tests/csharp/bin/Release/net10.0/Specs.dll --only WithinLimit
```

`--only WithinLimit` checks the method with that name and leaves out the rest. Look
for `ok` and `proved`. You can run the other examples from `tests/csharp` on this
page the same way. Those marked `ProveFails` print `ok` followed by `fails, as it
must`, because a failure is the expected result.

### Empty arrays and early answers

On an empty array, `All` and `Array.forall` return true, while `Any` and
`Array.exists` return false. LINQ's `Any()` without a predicate checks that the array
isn't empty.

These calls stop at the first element that decides the answer. The prover does the
same: it checks for exceptions only up to and including that element. Consider
`a.Any(x => checked((byte)x) == 0)`, where the cast overflows for 256:

| Array | What happens |
| --- | --- |
| `[0, 256]` | Returns true at the first element. The 256 is never converted. |
| `[256, 0]` | Throws at the first element. The prover reports the overflow. |
| `[1]` | Returns false, with no exception. |

The last two are different failures, so a spec that expects true needs a separate
input to show each. See the
[checked predicate tests](../../tests/conversions/PredicateCasts.cs).

### What is supported

Write the predicate as a lambda at the place where you call `All` or `Any`. It can
capture a limit or other values. It must be read-only.

Some things belong outside the predicate:

- **Assumptions**, such as `Prove.Assume`.
- **`Prove.UpTo` bounds.** `Prove.UpTo(length, bound)` limits a proof to inputs up to
  a certain length. The bound must be a constant that is zero or more. Zero still
  checks empty inputs.

These are unsupported or limited:

- A predicate that calls LINQ `Any` or `All` with another predicate. The prover
  reports `nested collection predicates`. It can't yet check which inner calls run or
  what effects they have.
- LINQ `All` and `Any` on an `IEnumerable<T>` parameter, and LINQ pipelines. Use
  `Contract.ForAll` for [collection parameters](../reference/collections.md#collection-interfaces).
- Reading array elements in an object invariant. The
  [usual restriction](../reference/arrays-and-spans.md#array-predicates-and-invariants)
  still applies here, because another reference to the same array can change them.

F# may compile these calls into loops. The prover recognizes the standard optimized
loops with simple predicates. For other loop shapes it works through the iterations,
up to its usual limit.

### Invoice lines as records

> DotNetProve 0.1.6 and earlier require explicit checks for null elements.
> To try this example with those versions installed, [run the prover from source](../cli.md#run-from-source).

The elements can be records. This spec assumes that every invoice line follows the
pricing rules, then shows that any line you pick has a positive quantity and a unit
price that isn't negative:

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

The index `i` stands for any valid position. Proving the claim for an arbitrary `i`
proves it for every line.

The predicate says nothing about null. With nullable checking enabled, a `Line[]`
parameter promises that every line is present, so the predicate can focus on the
pricing rules.

The caller has to keep that promise by filling every slot before passing the array
as `Line[]`. Both `new Line[3]` and `Array.zeroCreate<Line> 3` start with three null
slots. DotNetProve reports a missing line even if the called method reads only the
first slot. The message says `passes an array with a null element`.

If missing lines are valid inputs, use `Line?[]` in C# or `(Line | null)[]` in F#, and
check for null before you read a field. See
[nullable annotations](../reference/types-and-nullability.md#nullable-annotations).

The [C#](../../tests/csharp/BusinessArrays.cs) and
[F#](../../tests/fsharp/BusinessArrays.fs) tests also total paid decimal charges, copy
struct entries and fold over approved payments. See the
[layout and mutation limits](../reference/arrays-and-spans.md).

## Quantifiers

Some rules need the index as well as the element. "The array is sorted" compares each
element with the next one. For these, use `Contract.ForAll` and `Contract.Exists`. Both
take a range of indices and a predicate on the index:

- `Contract.ForAll(0, a.Length, i => a[i] >= 0)` checks **every** index in the range.
- `Contract.Exists(0, a.Length, i => a[i] == 7)` checks whether **at least one** index
  qualifies.

Statements about "every" or "at least one" are called **quantifiers**. For `[3, 7]`, both
of the statements above are true. For `[3, -1]`, both are false.

Both ranges include the lower bound and exclude the upper bound, so `(0, 3)` covers 0, 1
and 2. On an empty range, `ForAll` is true and `Exists` is false.

This function checks whether the part of an array from index `from` onward is sorted. Its
contract says so with a `ForAll`:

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

Each element is compared with the one after it. The last element has no next one, so the
predicate accepts that index first, with `i == a.Length - 1 ||`, and never reads past the
end.

Take `[1, 4, 2]` with `from` at 0. At `i = 0`, `1 <= 4` holds. At `i = 1`, `4 <= 2` is
false. So the `ForAll` is false, and `Sorted` must return false too.

The function calls itself on a shorter part of the array. The contract of that inner call
covers all the remaining pairs, so the prover only has to check one more pair. That's why
the proof works for arrays of any length. `Prove.Decreases` shows that the calls stop. The
[recursion page](recursion.md) explains this kind of proof step by step.

You can also:

- put one quantifier inside another, to compare each element with every later element
- use `Contract.Result<T>()` inside the predicate

See the [C#](../../tests/csharp/ForAll.cs) and [F#](../../tests/fsharp/ForAll.fs) tests.

### Quantifiers in postconditions

A method that changes an array often has to promise what it did **not** change. In an
`Ensures`, `Contract.OldValue(a[i])` is the element as it was when this call started. You can
use it inside `ForAll` or `Exists`.

This method clears the array from index `from` onward and leaves everything before it
untouched:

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

The two postconditions split the array. For `[7, 8, 9]` with `from` at 1, the first says that
index 0 still holds 7. The second says that indices 1 and 2 hold zero.

The first one is needed for the proof itself. The method writes the zero at `from`
**before** the recursive call. The caller knows only what the inner call promises, and that
call starts at `from + 1`. Its first postcondition says that everything before `from + 1`
stays the same, which includes the new zero. So the whole part from `from` onward is zero.

Without that postcondition, the inner call would be allowed to change the element again. The
test `ClearFirst` is the same method without it, and the prover reports `breaks its Ensures`.

### Index expressions and bounds

The index inside `OldValue` can be an expression. The
[reversal proof](../../tests/csharp/ForAll.cs) uses `Contract.OldValue(a[hi - 1 - (i - lo)])`
to say that each element came from the opposite end.

Inside `Contract.OldValue(...)`, use only:

- array reads
- arguments
- captured values
- simple arithmetic and comparisons
- conditional expressions whose branches supply a single value

In `Contract.OldValue(a[i] > 0 ? a[i] : 0)`, both the test and the
selected element use the array on entry. A condition outside it, such as
`i == k || a[i] == Contract.OldValue(a[i])`, can guard a read.
Calls and local variables of the predicate inside `OldValue` remain unsupported.

Other limits on `ForAll` and `Exists`:

- **Backward ranges.** As in .NET, a range given backwards, such as `ForAll(1, 0, ...)`,
  throws. The prover reports it.
- **Captures.** The lambda must capture something, such as the array. The compiler caches a
  lambda that captures nothing in a static field, which the prover refuses.
- **Spans.** The lambda can capture arrays and values. C# can't capture a span in a lambda.
  Copy the facts about the span into a `Requires` over an array, or use `Prove.UpTo`.
- **Writes.** The lambda must not write memory.
- **Index type.** The index is an `int`.
- **Sequences.** `ForAll(items, x => ...)` reads arrays, lists,
  [collection interfaces](../reference/collections.md#collection-interfaces), and
  [immutable](../reference/collections.md#immutable-collections) lists and arrays. Other sources,
  such as a LINQ query, are skipped.

### How the prover checks a quantifier

You can skip this section. It describes what the prover does internally.

The prover runs the lambda's body once, on an index that could be any number. The result
becomes one statement about every index in the range. The solver, Z3, is then asked in two
steps:

1. **At a few indices.** Each quantifier is replaced by a plain true-or-false value. It's tied
   to the real meaning only at the indices in play: every bound, and one example index per
   quantifier (its **witness**). For `ForAll`, the witness is an index where the predicate fails,
   if there is one. For `Exists`, it's an index where the predicate holds. Z3 now knows less than the
   whole truth. If it still finds no counterexample, there is none for the real question
   either. A fast solver for fixed-size integers can settle this step.
2. **With the real quantifiers.** Whatever the first step can't settle is asked again in full.

If the second step answers "unknown", the proof fails. It's never taken as proved.

## Bound an integer array

Use `Prove.Assume(Prove.LengthBetween(nums, 1, 100))` to require 1 through
100 entries. Use `Prove.Assume(Prove.AllBetween(nums, 0, 400))` to bound
every value. Both ends count in C# and F#. An empty array passes the value
test, so use both checks when at least one entry is required. These predicates
read the array and require a non-null input. See [House Robber](../leetcode/house-robber.md)
for both bounds and a read-only input.

## Array frame conditions

A caller needs to know which elements a method might change. `Prove.Modifies(a, lo, hi)`
permits writes to the elements of `a` from `lo` through `hi - 1`. Writes to any other memory
that existed on entry fail the check, unless another declaration permits them. Such a limit on writes is called a **frame condition**, or frame
for short.

This method clears one segment of an array:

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

For `[7, 8, 9]` with `lo = 1` and `hi = 2`, only index 1 may be written. The result is
`[7, 0, 9]`. From the contract alone, a caller learns two things:

- **Outside the segment**, every element is untouched. That comes from `Prove.Modifies`.
- **Inside the segment**, every element is zero. That comes from the `Ensures`.

The lines in the loop are [loop invariants](loops.md): facts that are true each time around.

To use a frame:

- Put `Prove.Modifies` after the method's preconditions.
- Define `CONTRACTS_FULL`, so that the compiler includes the declaration.
- Make sure the range is valid. The prover checks that the array exists on entry and that
  `0 <= lo <= hi <= a.Length`.
- Use `Prove.ReadOnly(a)` for an empty write range. It means exactly
  `Prove.Modifies(a, 0, 0)`. On its own it forbids writes to existing arrays.
  Other declared ranges still permit writes, even through an alias of `a`.
  Use `ReadOnly` only in a proof build. Its body throws if executed. If a
  report says `throws at Prove::ReadOnly`, upgrade the prover to match the
  annotation file or use `Prove.Modifies(a, 0, 0)` with the older tool.
- To permit several segments, on one or more arrays, repeat the declaration.

### Frames on a loop

You can also limit a single loop. Put the declaration between `Prove.Invariant` and
`Prove.Decreases`:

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

The loop may write from index 1 to the end. That is enough to prove that the first element is
unchanged, for every array that isn't empty. No invariant has to mention `a[0]`.

### What counts as a write

- **The range is fixed on entry** to the method or loop. In a loop, `Prove.Modifies(a, i, i + 1)`
  means the value `i` had at the start, so writing `a[i]` in the second iteration is outside it.
- **Every enclosing frame applies.** A loop must respect its own frame, the frames of any enclosing loops and its
  method's frame.
- **Other names for the array count.** A write through an alias, which is another variable that
  refers to the same array, is checked too.
- **Restoring a value doesn't help.** Writing outside the frame fails even if the code puts the
  original value back.
- **Local work is allowed.** You can update local numbers and allocate new objects.

A violation is reported as `writes outside Prove.Modifies`, or `writes outside loop
Prove.Modifies` for a loop.

### Calling helpers inside a frame

If a helper has a contract and may write memory, it needs its own `Prove.Modifies` before you can
call it inside a framed method or loop. The prover checks that what the helper may write fits
within what the caller may write. If the helper has no frame, the proof is skipped with
`a writing call to ... without Prove.Modifies inside a frame`.

Helpers without contracts need nothing extra. The prover checks their bodies as part of the caller.

See the [C#](../../tests/csharp/Modifies.cs) and [F#](../../tests/fsharp/Modifies.fs) proofs and
counterexamples.

## Permutations of byte arrays

A sorting method could return a perfectly sorted array and still be wrong, by losing a value. This
test does so:

```csharp
// Both arrays are sorted and have the same distinct values. One copy
// of 1 is lost and one extra copy of 2 appears.
[ProveFails("breaks Prove.EnsuresPermutation")]
public static void LostDuplicate(byte[] a)
{
    Contract.Requires(a != null && a.Length == 3 && a[0] == 1 && a[1] == 1 && a[2] == 2);
    Prove.EnsuresPermutation(a);
    Contract.Ensures(a[0] <= a[1] && a[1] <= a[2]);
    a[1] = 2;
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

[<ProveFails("breaks Prove.EnsuresPermutation")>]
let lostDuplicate (a: byte[]) =
    Contract.Requires(not (isNull a) && a.Length = 3 && a[0] = 1uy && a[1] = 1uy && a[2] = 2uy)
    Prove.EnsuresPermutation(a)
    Contract.Ensures(a[0] <= a[1] && a[1] <= a[2])
    a[1] <- 2uy
```

The array starts as `[1, 1, 2]` and ends as `[1, 2, 2]`. `Prove.EnsuresPermutation(a)` catches the
mistake. It's a postcondition which says that every byte value occurs as many times after the call
as before it. In other words, the elements may only be rearranged.

Swapping two elements keeps every count the same, even when both indices are equal or both bytes
have the same value:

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

Put the call beside the other contracts. It covers a whole, non-null `byte[]` that exists on entry.
To work on part of an array, also use `Prove.Modifies(a, lo, hi)` to protect the elements outside
that part, as in [QuickSort.cs](../../examples/quicksort/QuickSort.cs).

To check the promise, the prover picks an arbitrary byte value and tracks its count through the
writes. A write subtracts one if it replaces that value and adds one if it stores that value. In the
failing example, take the value 1: `a[1] = 2` replaces a 1 and stores a 2, so the count of 1 drops by
one. The initial count can be unknown because only the change matters.

Limits:

- When you call a method that has a permutation contract, you can rely on that contract. Without one,
  a call that may write the array can lose the count information.
- Element types other than `byte` are currently unsupported.
