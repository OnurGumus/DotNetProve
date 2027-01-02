# Arrays and spans

Use this page to look up which array and span code the prover can check, and
why it skipped a check or reported a failure you didn't expect. To learn how to
write a rule about an array, start with
[Check every element of an array](../topics/arrays.md).

| Look up | Section |
| --- | --- |
| Which span methods are supported | [Span operations](#span-operations) |
| What happens when two variables hold the same array | [Aliases and input limits](#aliases-and-input-limits) |
| Arrays of structs, classes or records | [Records in array slots](#records-in-array-slots) |
| Minimum, maximum, average and counts | [Empty inputs](#empty-inputs) |
| Sums, folds and rules about every element | [Array predicates and invariants](#array-predicates-and-invariants) |
| `new[] { 1, 2, 3 }` | [Array literals](#array-literals) |
| Very large arrays, and 16- and 32-bit targets | [Allocation limits](#allocation-limits) |
| Code shapes for tries and grids | [Array-backed prefix sets](#array-backed-prefix-sets), [Read-only square grids](#read-only-square-grids), [Binary grid traversals](#binary-grid-traversals) |

Three words appear throughout. A check is **skipped** when it uses something
the prover doesn't support, so your question stays open. A **false failure** is a
report of a problem that real code can't have. An **alias** is a second reference
to the same array or object.

## Span operations

For a local `ArraySegment<T>` over a scalar array, both the whole-array
constructor and the offset/count constructor check the array and range.
Use `Array`, `Offset`, `Count`, indexing and `AsSpan()` to inspect the view.
Writes through the segment or its span change the original array. The
segment index starts at zero and must be less than `Count`.

Spans of numbers behave as .NET defines them. Each exception that .NET throws
is reported: a range past the end, a destination that is too short, or null.

| Group | Supported |
| --- | --- |
| Create | `Span<T>.Empty`, `new Span<T>(array[, start, length])`, `AsSpan` of arrays and strings, implicit conversion from `string` to `ReadOnlySpan<char>` (null gives an empty span) |
| Read | The indexer, `Length`, `Slice` and ranges such as `s[1..3]` |
| Write | `Fill`, `Clear`, `Reverse` |
| Copy | `CopyTo` and `TryCopyTo` (as memmove, so overlapping spans are safe), `ToArray` |
| Count a value | `span.Count(value)` for `int` and `char` |
| Count selected characters | `ReadOnlySpan<char>.CountAny("?#".AsSpan())` with a literal set |
| Compare and search | `SequenceEqual`, `StartsWith`, and `IndexOf` and `Contains` for integers and chars |
| First or last match | `LastIndexOf(value)`, `IndexOfAny`, `IndexOfAnyExcept` and their `Last` variants on integer and character spans, with individual values or a span of values |
| Arrays | `Array.Copy` between arrays of one element type |

Limits:

- `SequenceEqual` and `StartsWith` compare element by element when one length is
  known and at most 64. Otherwise the prover knows only that equal spans have
  equal lengths and that unequal spans differ somewhere.
- `Count(value)` evaluates slices of known length up to eight directly.
  For longer or symbolic spans, the count is bounded by the length and
  tied to the contents at the time of the call. The
  [counting rules](../topics/loops.md#frequency-tables) relate it to
  updates of a table or counter. A failed induction alone leaves the
  result open.
- `CountAny` counts matching positions once, even for a repeated character
  in the set. It evaluates slices of known length up to eight directly.
  Longer or symbolic slices have counts between zero and their length.
  Prefix and suffix counts on the same string can guide a proof of
  [reversal](../topics/loops.md#reversing-selected-characters).
- `IndexOf` is exact when the span's length is a known constant of at most 64.
  Otherwise the result is −1 or an index that holds the value. The prover doesn't
  know that it is the first such index, or that −1 means the value is absent. This
  can only cause false failures.
- `ToArray` reports spans that may be longer than `Array.MaxLength`. It can reuse
  an empty array. The prover skips reference comparisons and separation checks
  that depend on whether such an empty array is shared.
- On ZeroCore, pass the SDK's `BflatLib.dll` with `--ref` to check `AsSpan` calls
  on numeric arrays. The prover follows the library code to the span constructor.
  The matching Zero libraries also support string slices, `Count` on spans of
  `int` and `char`, and `CountAny` on read-only character spans. The string
  checks cover copying characters with `ToCharArray()`, constructing a string
  from a character array or range, and searching with `Contains(char)`.
  `IndexOf(value)` on byte and character spans returns the first match or -1.
  Zero's two-string `Path.Combine` checks both platform separator conventions,
  including rooted paths and empty components.
  For integer arrays, the prover recognizes `Max()` and `Count(predicate)`
  when allocation and typed exception tracking are off. These summaries
  assume the supplied Zero libraries implement those operations correctly.

  Run `python3 tests/zero-algorithms/check.py DotNetProve.dll ZERO_LIB_DIR`
  with the .NET 11 SDK to test the summaries against real Zero assemblies.
  Add `--spans` to run just the span and path suite on SDKs without `CountAny`.
- On .NET, a constant-size `stackalloc` of 1 to 4096 bytes can initialize
  a `Span<T>` of fixed-width primitives. Each allocation gets separate storage.
  Uninitialized bytes are unconstrained when the method disables local
  initialization. Stack capacity, raw pointers and dynamic sizes are outside
  this model.

## Aliases and input limits

Two parameters can refer to one array. A write through one is then seen through
the other. The prover considers this case even when a spec only reads, so the
first rule here fails and the second is proved:

```csharp
[ProveFails("returns false")] static bool InputsDiffer(int[] xs, int[] ys) => xs != ys;
```

```csharp
[Prove, SeparateInputs] static bool SeparateDiffer(int[] xs, int[] ys) => xs != ys;
```

`[SeparateInputs]` says that callers never pass overlapping arrays or spans. The
examples come from [ArrayFields.cs](../../tests/csharp/ArrayFields.cs).

### Arrays in fields

Fields of classes and structs can hold arrays of numbers, in C# and F#. When the
code reads such a field, the prover considers every array it could hold:

- An array passed in as an argument
- An array already met in another field
- An array that the spec made and stored
- An array not seen before, of any length and contents
- Null, if the field's type allows it

Two fields, or a field and an argument, may hold the same array.

F#'s `Array.zeroCreate` may reuse an empty array. The prover skips reference
comparisons and separation checks when this could matter.

### Limits

- **More than 4 array arguments.** A spec that only reads takes them as separate,
  because there are too many ways in which they could be the same. Comparing two
  of them by reference is skipped.
- **Calls to a `[SeparateInputs]` method.** Don't pass it the same array twice, not
  even an empty one. Don't pass a span over an array together with an argument
  that may hold that array.
- **Arrays met in fields.** The prover follows at most 4 arrays of each element
  type. A spec that reaches more fails with a message such as
  `reaches more Int32[] arrays than the 4 modelled`. Raise the limit with
  [`--object-limit`](../cli.md#options).
- **Span arguments.** A span may be over an array that a field holds. If a spec
  takes a span, writes memory and reads an array field, it is skipped unless you
  mark it `[SeparateInputs]`.
- **`readonly` fields.** The prover may replay a constructor to learn the value of
  a `readonly` field. If that constructor reads an array field, the prover treats
  the value as unknown. This can produce false failures.

## F# list arrays and copies

An array such as `int list[]` can contain both null slots and real empty
lists. `Array.zeroCreate<int list> 2` starts with two null slots.
Assigning `[]` to one slot leaves the other null. The prover tracks
aliases of the array and preserves the immutable contents of each list.
It also handles lists of packed structs with same-width integer fields.
Taking a slot by address and comparing lists by reference are unsupported.

For arrays of integral values and supported packed structs, `Array.copy`
preserves the length and elements. Writing the copy leaves the original
unchanged. A null source throws `ArgumentNullException`.

## Records in array slots

One-dimensional arrays can contain structs or sealed classes derived
directly from `object`. C# and F# records count. Fields can hold numbers,
Booleans, enums, options of those, or nested structs of scalar fields.
A sealed class may also have an object reference that the check never reads.
For example, a scan can read each parcel's coordinates even when the parcel
also points to an owner. See `parcelHeight` and `parcelOwner` in the
[F# tests](../../tests/fsharp/StructContents.fs).

Two input slots can share the same F# `Some` object. If they do, both
have the same payload. Equal payloads may also belong to distinct wrappers.
A new `Some` stored into an array keeps its identity and cannot alias a
wrapper that was already present on entry.

The prover also recognizes a forward search that starts at index zero,
stops at the first match and sets a Boolean flag only on a match.
The `hasLower` example in the same file checks a nested coordinate.
The index must advance by one on either branch. Other loops still use
the usual loop checks.
[Invoice lines as records](../topics/arrays.md#invoice-lines-as-records) has a
worked example.

What works:

- Reading fields and calling simple getters.
- Replacing an array slot, and copying struct values.
- Holding the array in a field. Two fields, or a field and an array parameter, can
  refer to the same array.

Null elements:

- [Nullable annotations](types-and-nullability.md#nullable-annotations) apply
  separately to the array and to its elements.
- A new array of a reference type starts with null slots.
- Without element annotations, a slot of an input array may also be null.
- For an array reached through a field of an input object, check for null
  elements even if the field is declared as `Line[]`.

Skipped or unsupported:

- The prover first represents a reference element by its field values and a null
  flag. When a check needs identity, it tries
  [shared objects](#writing-to-an-object-in-an-array) instead. That works for sealed
  classes whose fields are all numbers, Booleans or enums. For other classes it
  skips identity comparisons and writes that could change a stored object.
- Reading a nested object reference, even just to compare identities, is
  skipped. Struct elements with object references, elements with string fields
  and arrays of classes with object invariants are unsupported. See
  [strings](text-and-numbers.md#strings) for what works with them.
- Record arrays have a logical layout, meaning that the prover tracks fields and
  not bytes. Raw byte access, span views and replay of record array inputs are
  unsupported.

### Writing to an object in an array

Two slots can hold the same object, and so can a slot and a parameter. This spec
from [SharedObjects.cs](../../tests/csharp/SharedObjects.cs) stops two cars:

```csharp
public sealed class Car { public bool On; public int Km; }

static void Start(Car car)
{
    Requires(!car.On);
    Ensures(car.On);
    car.On = true;
}

[ProveFails("breaks the Requires of SharedObjects::Start")]
static void StartTwice(Car[] cars)
{
    Requires(cars.Length == 2 && !cars[0].On && !cars[1].On);
    Start(cars[0]);
    Start(cars[1]);
}
```

The second call fails because both slots can hold one car. The counterexample
gives that car one number:

```text
breaks the Requires of SharedObjects::Start at SharedObjects::StartTwice IL_002e when cars = 2 items [Car#1 { On = false, Km = 0 }, Car#1]
```

Add `!ReferenceEquals(cars[0], cars[1])` to the precondition when the cars must
differ. In a loop, write an invariant about the finished slots, such as
`ForAll(0, i, j => cars[j].On)`. A precondition that says every pair of slots
differs can leave a loop undecided.

After a call, the prover forgets every field that the callee can write, even if its
contract doesn't mention the field.

## Array predicates and invariants

Numeric arrays and [arrays of records](../topics/arrays.md#invoice-lines-as-records)
support these checks in C# and F#:

- [Element predicates](../topics/arrays.md#array-predicates), such as "every
  quantity is positive".
- [Integer and decimal sums](../topics/totals.md#invoice-totals). A decimal sum
  needs a proven length of at most eight.
- [Seeded folds](../topics/totals.md#folds-over-arrays), which build up a result
  from a starting value. For arrays of any length, folds can prove bounds on a
  numeric running value. They can also prove
  [state transitions](../topics/state-machines.md) over enum commands.

An object invariant is a rule that a class promises to keep between calls. It can
use an array's length. Reading the array's elements in an invariant is
unsupported, because another reference can change them without calling a method
on the owner.

### Filtered and mapped arrays

In C#, `Where` and `Select` over an integral array can be followed by `All`, `Any`,
`Count`, `LongCount` or `Sum`. See [LinqQueries.cs](../../tests/csharp/LinqQueries.cs).

```csharp
[Prove] static bool Filtered(int[] a) => a.Where(x => x > 0).All(x => x > 0);
[ProveFails("divides by zero")] static bool UnguardedDivision(int[] a) => a.Select(x => 10 / x).All(x => x <= 10);
```

A query reads the array when the last call runs, so it sees writes made after the
query was created. `All` and `Any` stop at the first answer and `Count` visits every
element. Collecting the result with `ToArray` or `ToList` after `Where` is skipped
here. [List pipelines](../topics/list-pipelines.md) shows comparisons of collected results.

### Empty inputs

```csharp
[NoThrow]
static double GuardedMean(int[] scores) =>
    scores == null || scores.Length == 0 ? 0 : scores.Average();
```

On an empty `int[]`, LINQ `Min`, `Max`, `Average`, `MinBy` and `MaxBy` throw
`InvalidOperationException`. For example, [`Mean`](../../tests/csharp/EmptyInputs.cs)
checks only for null and fails with `scores = 0 items []`. `GuardedMean`
handles both cases. Use the fallback your application requires.
The prover also recognizes `MemoryExtensions.Min` and `Max` on
`ReadOnlySpan<int>`, including calls compiled from array syntax on .NET 11.
A null array converts to an empty span. A null LINQ source throws
`ArgumentNullException`.

- The integer minimum and maximum occur in the array and bound every
  element. With a read-only integer selector, `Min`, `Max` and `Average`
  operate on the projected values. `MinBy` and `MaxBy` return the first
  original item with the winning key. For example, on `[23, 11, 21]`,
  `Min(x => x % 10)` returns 1 and `MinBy(x => x % 10)` returns 11.
  A throwing selector stops the scan at the first exception.
- `Count()` and `LongCount()` equal the length, including zero. With a
  read-only predicate, the prover checks each evaluation. For longer
  inputs it bounds the count and checks when none or all match.
  It can also prove that a [C# counting loop](../topics/loops.md#counting-matching-elements)
  and a LINQ count agree for every length by comparing their predicates
  at an arbitrary index.
- The prover evaluates averages and predicate counts exactly for a proven
  length of at most eight. For longer inputs an average has an unknown
  value. A result that depends on an abstract value can remain inconclusive.
- These LINQ checks also apply to [exact integer lists](collections.md#aggregation-and-search).
  Arbitrary enumerators and custom comparers are outside this model.

For `int?[]`, `Min()`, `Max()` and `Average()` ignore null entries. All three
return null when the array is empty or contains only nulls. For example,
`new int?[] { null, -5, null, 8 }` has a count of 4 and an average of 1.5.
Check [`HasValue`](types-and-nullability.md#nullable-value-types) before
reading `Value`. A length check alone cannot guarantee a result. Even for a
longer array, the prover can detect a missing value when all items are null.
Counterexamples show up to three complete nullable items, for example
`4 items [-1, null, 0, ...]`.
On .NET 11, the implicit array conversion for `Min()` and `Max()` can turn
a null array into an empty span. Explicit `Enumerable.Min` and
`Enumerable.Max` still reject a null source.

F# `Array.min`, `Array.max`, `Array.minBy`, `Array.maxBy` and `Array.averageBy float`
on integer arrays follow the [F# list rules](fsharp-lists.md#empty-inputs-to-min-max-and-average).
Use `Array.isEmpty` on a non-null array or check its length. For F# arrays of
`float` (double precision), the optimized loops for `Array.average`, `Array.min`
and `Array.max` also support empty-input checks. The prover follows the
floating-point operations in order when the loop fits within the loop
limit. Otherwise it leaves the numeric result unknown.

## Array literals

An array literal such as `new[] { 1, 2, 3 }` works. C# and F# can store its bytes in
the assembly and copy them into a fresh array with
`RuntimeHelpers.InitializeArray`. The prover follows that copy for fixed-width
integers, `bool`, `char`, `float`, `double` and enums with a single known
fixed-width integer field. Missing or ambiguous enum definitions leave the
check unresolved. The CLI looks for `System.Reflection.Metadata` in the
selected runtime to resolve locals such as `ILOpCode`.

For [constant spans](../../tests/framework-values/FrameworkValues.cs), the
prover recognizes the compiler's byte and UTF-8 data constructors and
`RuntimeHelpers.CreateSpan` for integral tables. The terminating zero of a
`u8` literal lies outside the span. When a module also uses
`Unsafe.AsRef` or `MemoryMarshal.GetReference`, the verifier conservatively
skips these data fields and copies that could share their storage.

Each array has its own storage, even when two literals use the same stored data.
Assigning to an element later replaces the copied value.

The prover checks the framework call, the layout of the local data field and the
exact number of bytes. It accepts a compiler-generated storage struct only when
the struct is a plain nested type with explicit layout, no fields and no custom
attributes.

It skips the copy when:

- The data might change.
- An instruction branches into the initializer.
- The element type or layout is unsupported.

General field handles and ZeroCore initializers are also unsupported. See the
[C# cases](../../tests/conversions/ConstantArrays.cs) and
[F# cases](../../tests/fsharp/ArrayPredicates.fs).

## Allocation limits

You can skip this section unless your arrays can get very large or you check a
16- or 32-bit target.

A fresh array must fit the prover's `Array.MaxLength` limit. On 32-bit .NET, the
array's data must also leave at least 12 bytes for the object header, the method
table pointer and the length. These checks apply to:

- Array creation
- Span copies
- The smallest storage that could back a list

Input lists and vectors use the same limits where their storage size is known.
Spans over native memory can have more elements than a managed array.

### Arrays that are alive at the same time

On 16- and 32-bit targets, several arrays can each fit and still be too big
together. The prover checks for fresh arrays whose lifetimes overlap in a single
method invocation. For example, if a method allocates three 1.5 GiB arrays and
then reads all three, the 32-bit check fails.

How it counts:

- An older array that is read after a new allocation must have survived that
  allocation.
- A second reference to the same array adds no storage.
- A span copy can need the source and the destination at once. Only a successful,
  nonempty copy accesses both.
- Reading a span's stored length doesn't need its array.
- After two branches meet, the prover keeps the allocations common to both paths
  and remembers which path used each array.
- In an inlined F# array scan, a predicate's reads count only when the scan
  reaches them.
- Different iterations of a sum or fold can read different arrays. For reductions
  longer than eight items, the prover uses bounds or an invariant. If those allow
  an overlap that exceeds the address space, the proof can be inconclusive.

The result is a lower bound on the storage in use at one time. The check can miss
arrays kept alive by other calls, fields or inputs. Proofs still assume that the
heap has enough space, including alignment and other allocator overhead.

### ZeroCore inputs

This section applies only to code built for ZeroCore.

- An input may have any nonnegative Int32 count that fits the modeled payload
  limit.
- The 32-bit ZeroCore and 16-bit checks count payload bytes alone.
- The prover cannot infer a target allocator's count limit from ZeroCore metadata.
  It checks fresh allocations against the host's `Array.MaxLength`, which is
  conservative. Copying a ZeroCore `byte[]` can therefore report a possible failure
  on both 32- and 64-bit targets. If callers guarantee that bound, state it as a
  precondition.
- The 16-bit mode requires that a managed array length fits a signed 16-bit
  integer when it is read, to avoid sign extension.

### Reference and struct arrays

- Reference arrays use the native pointer size, even when the prover represents
  each element by its fields.
- For a new fixed-length struct array on a 32-bit CLR target, the allocation
  can fit even if padding makes the element size uncertain. The prover checks
  whether the length would fit with the maximum CLR component size of 65,535
  bytes. If this bound cannot establish that the allocation and other live
  arrays fit, the check stays unresolved. See [SmallPaddedRows and LivePaddedRows](../../tests/array-limits/ArrayLimits.cs).
- For inputs of uncertain size the prover keeps the element-count limit.
  The 16-bit and ZeroCore targets still require a known element size for
  new nonempty arrays.

## Array-backed prefix sets

A prefix set, or trie, stores words in a tree with one node per character.
[Prefix sets](../topics/prefix-sets-and-grids.md#prefix-sets) shows the check. This
section lists the C# code it recognizes.

- The class is compiled with optimizations and starts with a fresh root.
- Each node contains a Boolean flag that marks the end of a word, and a fixed array
  of nullable children. Each node constructs its own array of up to 65,536 slots.
- The class and node definitions are in the same assembly.
- The code walks the string with `foreach`, and uses the current character minus a
  constant as the index.
- The insertion can use `??=`, or a null check and an assignment.
- Both queries call the same read-only lookup. It returns null on a miss and the
  final node otherwise. The checker reads the actual Boolean result of each
  wrapper.
- The bounds are literals. The method names are literals or `nameof`.

The proof assumes that allocations succeed and that the object is used by one
caller at a time, through the named operations. It covers inserting the same word
twice.

It does not model deletion, external writes, empty keys, arbitrary recursive heaps
or dictionary-backed nodes. Other compiled forms can be skipped.

A separate verdict for a constructor checks only the initialization. Look at the
verdict of the history spec, the one that calls `Prove.PrefixSet`, for the rest.

## Read-only square grids

An `int[][]` is a jagged array. The outer length counts rows. Each row
can be null, empty or a different length. When the input must be a
nonempty square with side at most 200, state both requirements directly.

```csharp
Prove.Assume(1 <= grid.Length && grid.Length <= 200);
Prove.Assume(Contract.ForAll(0, grid.Length, r => grid[r] != null && grid[r].Length == grid.Length));
```

Use a static Boolean C# spec with `int[][] grid` first. Additional
parameters can be `int` values such as a row and column. Use optimized
IL and a 32- or 64-bit target. Import `System.Diagnostics.Contracts` for
`Contract.ForAll`.

For `grid[r][c]`, DotNetProve checks `r` against the outer length,
checks that the row exists and checks `c` against that row's length.
For ragged input, use `grid[r].Length` as the inner bound once you know
the row exists. Cells are arbitrary signed integers. Repeated reads of
a coordinate agree, and rows may share storage. The model supports
lengths, null checks and direct reads. Writes, address-taking and
comparisons of row identity remain unsupported.

### Count ordered pairs

Write a reference sum in a static C# helper. For each position add one
when a read-only predicate holds and zero otherwise. Compute the sum
before calling the implementation.

```csharp
static bool Positive(int[][] grid, int row, int col) => grid[row][col] > 0;

static int SumPositive(int[][] grid)
{
    int total = 0;
    for (int r = 0; r < grid.Length; r++)
        for (int c = 0; c < grid.Length; c++)
            total += Positive(grid, r, c) ? 1 : 0;
    return total;
}

[Prove, NoThrow, NoOverflow]
static bool CountsPositiveCells(int[][] grid)
{
    Prove.Assume(1 <= grid.Length && grid.Length <= 200);
    Prove.Assume(Contract.ForAll(0, grid.Length, r => grid[r] != null && grid[r].Length == grid.Length));
    int expected = SumPositive(grid);
    return CountPositive(grid, 1) == expected;
}
```

The [positive-cell example](../../tests/csharp/GridComponents.cs) tests a
single value. [Equal Row and Column Pairs](../leetcode/equal-row-and-column-pairs.md)
uses the same pattern with a predicate over whole sequences.

Inference recognizes two nested zero-based loops with unit increments
and a static Boolean predicate taking the grid and two indices. It checks
the reference addition and the implementation's conditional increment
against the number of matches in the positions already visited. The
current bound requires proving that the side is at most 46,340 so even
the largest possible count fits in an `int`. A simple loop returning
early on an unequal pair of cells can also use inference.

When induction fails in C# or F#, the prover can retry from entry on
squares of side one and two to confirm a false return or a bad index.
Those small examples can only refute a claim. An inconclusive induction
leaves the proof open.

## Tracking an occurrence through sorting

Use `Prove.SortedIndex(values, i)` to find the zero-based position of one
occurrence in ascending signed integer order. The array must be non-null
and `0 <= i && i < values.Length`. Equal values take consecutive positions
in original index order. For example, consider priorities [7, −1, 7].

| Original index | Priority | Sorted index |
| --- | --- | --- |
| 0 | 7 | 1 |
| 1 | −1 | 0 |
| 2 | 7 | 2 |

The position counts smaller values plus equal values at earlier indices.
This gives every occurrence a different slot. The tie rule names copies
of the same integer and requires no stability guarantee from the sort.

In a separate spec, save `values[i]` and `Prove.SortedIndex(values, i)`
before calling code that might change the input. If the result is an
ascending permutation, the saved position must contain the saved value.
For a result that counts a matching suffix, check the count bounds and
that `position >= values.Length - count` agrees with the predicate on
the saved value. Use an arbitrary valid index to cover every occurrence.
See [priority slots](../../tests/csharp/SortedArrays.cs) and
[Successful Pairs](../leetcode/successful-pairs-of-spells-and-potions.md).

The model supports whole `int[]` arrays, C# `(int[])values.Clone()` and
`Array.Sort(values)`, and F# `Array.sort values`. The C# sort changes
the array seen by every alias. Cloning first or using the F# function
keeps the input order. The verifier assumes the framework operations
succeed and implement their copying and ascending permutation contracts.
Custom comparers and sorting inside quantified predicates are unsupported.
The marker is for proofs only and throws at runtime.

For fixed lengths up to eight, the verifier computes each rank from
pairwise comparisons. For general lengths it relates observed indices
and sorted reads to the same input snapshot. If these facts are too weak,
the proof stays unresolved. An abstract assignment alone cannot establish
a counterexample.

### Sorting parallel arrays

When two columns describe the same rows, `Array.Sort(keys, items)` applies
one permutation to both. For example, sorting deadlines with job IDs keeps
each ID with its deadline. Equal keys can appear in either order. Reversing
both arrays with `Array.Reverse` preserves the pairs in descending key order.
Reversing just one column can break the pairing.

The model assumes the framework contracts for these operations on whole
`int[]` arrays. Paired sorting requires distinct, non-null arrays of equal
length. Sorting separate copies also works when the original inputs alias.
The prover tracks reads through the permutation and checks that distinct
sorted positions refer to distinct original rows. See
[PairedJobs](../../tests/csharp/SortedArrays.cs).

## Scoring fixed-size subsets

Use `Prove.MaxOverSubsets(length, count, score)` in a separate spec to
ask for the largest `long` score among all choices of exactly `count`
distinct indices in `[0, length)`. Require `1 <= count <= length`.
Pass a read-only scoring function. Within it, `Prove.Sum(values, chosen)`
returns a `long` and `Prove.Min(bonuses, chosen)` returns an `int`. Both
arrays must have the specified length. These markers throw at runtime.

For example, choose two jobs with fees `[9, 7, 7]` and bonuses `[-2, 5, 3]`.
The score is the sum of the fees plus the smaller bonus. Choosing the
last two jobs gives 7 + 7 + 3 = 17. Either pair containing the first job
scores 14. Adding the best fee sum to the best minimum bonus would give
19, which no single pair earns. See the checks in
[C#](../../tests/csharp/SortedArrays.cs) and [F#](../../tests/fsharp/PriorityLoops.fs).

For constant lengths up to five and a constant count, the prover evaluates
every choice. For symbolic sizes it bounds an arbitrary choice and compares
it with a feasible candidate, such as the largest entries in one column.
A paired descending scan can supply a prefix containing that candidate.
The solver may leave a score unresolved if these bounds are insufficient.
See [Maximum Subsequence Score](../leetcode/maximum-subsequence-score.md).

## Interval packing and covering

Suppose two jobs run from 1 to 2 and from 2 to 3. Can you accept both?
If one job can start when the other finishes, yes. If both jobs need the
machine at time 2, only one fits. The two cases also differ in how many
inspection times you need to see every job running.

| Bounds | Is the start included? | Jobs that fit | Inspection times |
| --- | --- | --- | --- |
| `IntervalBounds.OpenClosed` | No | Both | 2 and 3 |
| `IntervalBounds.Closed` | Yes | One | 2 |

Use a separate C# or F# Boolean spec with one `int[][]` input. Start with
`Prove.Assume(Prove.Intervals(jobs, 5000))` if the input contains 1 to
5,000 non-null pairs with `start < end`. Choose a constant limit that
covers the real input domain. Coordinates can be any signed 32-bit values.
Repeated rows and equal finish times are allowed.

Return `Prove.PackingAndCover(jobs, IntervalBounds.OpenClosed, Reserve(jobs))`.
This checks two facts about the returned number k.

1. You can choose k pairwise disjoint jobs.
2. You can choose k points so every job contains at least one of them.

A point can hit at most one member of any disjoint selection. The two
facts together show that k is both the largest selection and the smallest
number of points. If the method returns the number rejected, use
`jobs.Length - Reserve(jobs)` as the last argument. For a method that
returns the fewest inspection times with both endpoints included, use
`IntervalBounds.Closed` and pass the result directly.

The current verifier handles optimized methods that sort rows in place
by their finish time, project the two columns, then call a static scan.
It checks the C# `Array.Sort` comparison using `CompareTo` and both
`Array.ConvertAll` selectors, or the F# `Array.sortInPlaceBy` key and
both inlined `Array.map` loops. It assumes successful allocation and the
framework contracts for sorting and mapping. Sorting may reorder the
input. Every occurrence must survive in the same position in both columns.
No particular tie order is required.

The scan starts with the first finish time and a count of one. For each
following row the verifier checks that the scan either keeps a point
that hits the row or selects a disjoint row and adds its finish time.
It checks progress, arithmetic and the return expression. A failed
induction or an unsupported sort leaves the proof unresolved. The markers
throw at runtime. See the [reservation checks](../../tests/csharp/IntervalQueries.cs)
and the [two public methods](../leetcode/proof-steps.md#intervals).

## Graph traversals

Use a separate optimized C# or F# Boolean spec with one graph argument.
Call the query on the original graph, either directly or on a fresh,
fieldless receiver with an empty constructor. Give a positive constant
vertex limit that covers all intended inputs.

| Assumption | Input domain | Compare the query with |
| --- | --- | --- |
| `Prove.IsAdjacencyList(graph, limit)` | A nonempty `IList<IList<int>>` of at most `limit` rows. Each entry is a valid zero-based vertex index. | `Prove.ReachableFrom(graph, 0).Count` or its equality with `graph.Count` |
| `Prove.IsUndirectedMatrix(graph, limit)` | A nonempty square symmetric `int[][]` with at most `limit` rows containing only zeros and ones. | `Prove.ComponentCount(graph)` |

Lists and rows must be non-null, finite and stable. The list model assumes
ordinary collection semantics. Count and valid indexing succeed, enumeration
yields each entry in order and cleanup succeeds without side effects.
Duplicate destinations and cycles are allowed. The matrix model interprets
a one as an edge. A vertex with no edges forms its own component.

The verifier recognizes a fresh Boolean mark array and a `Stack<int>`
drained with `TryPop` or a positive count test followed by `Pop`.
The list search starts at zero, enumerates the outgoing row and counts
either reached or remaining vertices. The matrix search scans all seeds,
counts each unmarked seed and scans every column of each popped row.
The verifier checks marks, pushes, counter arithmetic, scalar helpers
and the return expression. The proof assumes successful allocation
on 32- and 64-bit targets.

See the [walkthrough](../topics/prefix-sets-and-grids.md#searching-a-graph)
and [regression tests](../../tests/csharp/GraphQueries.cs). A concrete
failure shows the input rows. An unsupported source, loop shape or
inconclusive induction leaves the comparison unresolved.

### Tree edge lists

`Prove.IsTree(n, edges, limit)` means that `1 <= n <= limit` and
`edges` has exactly `n - 1` rows. Each row contains two distinct indices
in `0..n-1`. Ignoring direction, these pairs form a connected tree.
The arrays and rows are non-null. Edge order is arbitrary.
`Prove.TreeParents(n, edges, root)` gives each vertex's parent when
rooted at `root`, with −1 for the root itself.

For a [direction count](../topics/prefix-sets-and-grids.md#counting-edges-in-a-rooted-tree),
pass `n` and `edges` to the public query. Use the same inputs with root
zero for the parent array. Compare the result with a separate helper
using LINQ `Count` and either `parent[e[1]] == e[0]` or
`parent[e[0]] == e[1]`. Choose a constant limit from 1 to 1,000,000.

The query builds an array of fresh lists of integer pairs, one per
vertex. Each edge adds an entry to each endpoint's list, storing the
other endpoint and one of the two original indices. A stack of vertex
and parent pairs starts at `(0, -1)`. The verifier checks the list
enumeration, child scheduling and count updates, including scalar helpers.
It assumes successful allocation and ordinary collection semantics at
32 and 64 bits. Unrecognized adjacency construction or inconclusive
induction leaves the claim open.

## Grid distances

Use an optimized C# or F# Boolean spec. Start with
`Prove.Rectangular(grid, maxRows, maxColumns)` in an assumption.
The grid and all its rows are non-null. Both dimensions are positive
and bounded by the supplied constants. The verifier requires their
product to be at most `int.MaxValue / 32` to allow for queue growth.
It assumes successful allocation on 32- and 64-bit targets.

`Prove.Distances(sources, passable, targets, Adjacency.Orthogonal)`
takes three selections on the same input before mutation. It returns
the shortest distances from any source to each target in row-major
order, starting at zero and entering only passable positions. Each
move crosses one shared side. Unreachable positions receive −1.
The current verifier supports these two forms.

- For a `char[][]` grid and an `int[]` coordinate, assume
  `Prove.IsCell(grid, position, value)`. This requires exactly two
  indices, row first, naming a valid cell with that character.
  Use `Prove.Cell(grid, position)`, `Prove.Cells(grid, value)` and
  `Prove.Boundary(grid)` as the three selections. Take the minimum
  positive distance with −1 as the default.
- For an `int[][]` grid, assume `Prove.DisjointRows(grid)`. Each row
  must have its own storage because the search writes to the input.
  Select the sources and passable positions with `Prove.Cells` using
  two distinct integer constants. Use the passable positions as the
  targets too. Return −1 if any distance is −1. Otherwise take the
  maximum with zero as the default.

Compare the public result with the saved answer. The recognized search
uses a queue of row, column and distance triples. It marks cells at
insertion, using a separate Boolean grid for a single starting position
or writing the source value into a newly reached target. The latter
form scans all starting positions before the first pop. The verifier
checks each call to the shared neighbour function, including its captured
arguments, the bounds checks and counter updates. See the
[worked examples](../topics/prefix-sets-and-grids.md#shortest-distances-on-a-grid).
An unrecognized shape or an inconclusive induction leaves the claim open.

## Binary grid traversals

The [connected component check](../topics/prefix-sets-and-grids.md#counting-connected-components)
counts groups of touching cells in a grid. This section lists the code it
recognizes. For complete examples, see
[GridComponents.cs](../../tests/csharp/GridComponents.cs) and
[Number of Islands](../../examples/algorithms/NumberOfIslands/Solution.cs).

The spec:

- It is a static Boolean C# method with one `char[][]` parameter.
- It starts with `Prove.Assume(Prove.BinaryGrid(grid, maxRows, maxColumns))`, using
  positive integer literals.
- Select cells once with `Prove.Cells(grid, '0')` or `Prove.Cells(grid, '1')`.
  Query `Prove.ComponentCount(cells, adjacency)` once before calling the inline
  integer traversal. `Prove.Components4(grid, value)` remains shorthand for
  selecting that value and counting with `Adjacency.Orthogonal`.
- The dimension limits must leave room for the worklist (the queue or stack of
  cells still to visit) to double its capacity, with two 32-bit coordinates per
  entry. As for other allocations, the model assumes enough memory.

The traversal:

- It is compiled with optimizations and scans the grid row by row.
- It uses a fresh visited array, either `new bool[rows, cols]` or
  [`new bool[rows * cols]`](../../examples/algorithms/NumberOfIslands/Solution.cs).
- For the flat form, every read and write must use `row * cols + column`. The
  dimension limits keep the product in range, and the coordinate checks ensure that
  each cell has a unique in-bounds index.
- The worklist is a `Queue<(int, int)>` or `Stack<(int, int)>`.
- A local array must cover exactly the selected directions. For
  `Adjacency.Orthogonal`, use up, down, left and right. For `Adjacency.EightWay`,
  include all four diagonal offsets too.
- The code marks a cell and adds it to the worklist, then drains the worklist with a
  `foreach` over the offsets.

The checker makes sure that bounds are tested before each read, and that a cell is
marked and inserted with the same coordinates. The input grid stays read-only.

The prover can skip other jagged-array operations, recursive fills, different
offset sets and unsupported compiled control flow.

The prover first checks the traversal itself, by induction. That means showing that
each step keeps the bookkeeping correct, whatever the grid. Only then does it use
the final count to refute the caller. If the induction fails or is incomplete, the
comparison stays unresolved. See the
[offset counter example](../../tests/csharp/GridComponents.cs).
