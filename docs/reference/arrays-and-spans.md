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
| Following a public method through a copy or sort | [Checked projections](#checked-projections) |
| Selecting scores, workers or matching products | [Ordered selection](#ordered-selection) |
| Ordered survivors after neighboring pairs collide | [Adjacent collisions](#adjacent-collisions) |
| Very large arrays, and 16- and 32-bit targets | [Allocation limits](#allocation-limits) |
| Code shapes for tries, grids and graphs | [Array-backed prefix sets](#array-backed-prefix-sets), [Read-only square grids](#read-only-square-grids), [Binary grid traversals](#binary-grid-traversals), [Graph traversals](#graph-traversals) |

Three words appear throughout. A check is **skipped** when it uses something
the prover doesn't support, so your question stays open. A **false failure** is a
report of a problem that real code can't have. An **alias** is a second reference
to the same array or object.

## Span operations

Spans of numbers behave as .NET defines them. Each exception that .NET throws
is reported: a range past the end, a destination that is too short, or null.

| Group | Supported |
| --- | --- |
| Create | `Span<T>.Empty`, `new Span<T>(array[, start, length])`, `AsSpan` of arrays and strings |
| Read | The indexer, `Length`, `Slice` and ranges such as `s[1..3]` |
| Write | `Fill`, `Clear`, `Reverse` |
| Copy | `CopyTo` and `TryCopyTo` (as memmove, so overlapping spans are safe), `ToArray` |
| Count a value | `span.Count(value)` for `int` and `char` |
| Count selected characters | `ReadOnlySpan<char>.CountAny("?#".AsSpan())` with a literal set |
| Compare and search | `SequenceEqual`, `StartsWith`, and `IndexOf` and `Contains` for integers and chars |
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
  For integer arrays, the prover recognizes `Max()` and `Count(predicate)`
  when allocation and typed exception tracking are off. These summaries
  assume the supplied Zero libraries implement those operations correctly.

  Run `python3 tests/zero-algorithms/check.py DotNetProve.dll ZERO_LIB_DIR`
  with the .NET 11 SDK to test the summaries against real Zero assemblies.
- `stackalloc` isn't modelled (#2).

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

- The prover represents a reference element by its field values and a null flag,
  not by its identity. It therefore skips identity comparisons, writes that could
  change a stored object's fields through an alias, and calls or loops that
  could make the recorded values out of date.
- Reading a nested object reference, even just to compare identities, is
  skipped. Struct elements with object references, elements with string fields
  and arrays of classes with object invariants are unsupported. See
  [strings](text-and-numbers.md#strings) for what works with them.
- Record arrays have a logical layout, meaning that the prover tracks fields and
  not bytes. Raw byte access, span views and replay of record array inputs are
  unsupported.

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
integers, `bool`, `char`, `float` and `double`.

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

## Adjacent collisions

A signed line is an array of nonzero Int32 values. Positive entries
move right and negative entries move left. When a positive entry meets
a negative one, keep the larger magnitude in its original direction.
A tie removes both. Check the full survivor array in order.

```csharp
[Prove, NoThrow, NoOverflow]
static bool FinalSurvivors(int[] rocks)
{
    Prove.Assume(Prove.SignedLine(rocks, 10000, 1000));
    return Prove.CollisionSurvivors(rocks, new Solution().AsteroidCollision(rocks));
}
```

Use positive literal limits on length and magnitude. The maximum length
must be between 2 and 268,435,455 to accommodate list growth. Empty and
singleton inputs remain in the domain. See the [paired C# and F# example](../leetcode/proof-steps.md#asteroid-collision).

The supported scan reads the array from left to right, using a fresh
`List<int>` or F# `ResizeArray<int>` as a stack. Guard the top read with
the arrival’s live flag and a positive stack count. Use separate pure
static helpers for the collision test and the signed outcome. A positive
score means the top wins, a negative score means the newcomer wins and
zero means both disappear. Remove only the last entry and retest a live
arrival after each removal. Append it if it survives and return `ToArray()`.

The prover checks the helpers on arbitrary legal pairs and validates
the compiled scan, including the retry branch and the final copy.
It assumes standard list semantics and sufficient memory. A different
stack representation or an unsupported helper can leave the check open.

## Checked projections

A projection describes an input by the arrays a public method prepares.
For example, [Maximum Twin Sum](../../examples/algorithms/PairSum/Proof.cs)
uses the values of a finite acyclic list in head-to-tail order.

```csharp
[ProofProjection]
static int FromChain(int[] values) =>
    new Solution().PairSum(Prove.ChainWithValues<ListNode>(values, "next", "val"));
```

Call the adapter directly from a separate Boolean `[Prove]` spec. In this
example the spec bounds the length and each value, calls `FromChain(values)`
and checks that the result bounds all reflected sums and equals one of them.
The prover reads the compiled adapter and public method, checks that the
snapshot emits each node value in order, then interprets the actual static
calculation on the copy. Each nonempty snapshot has separate storage,
even if two tree descriptions use the same array. Reference comparisons
can remain unresolved when an empty array might be shared. In a loop
that writes results, declare the writable buffers with `Prove.Modifies`
so the proof can retain the contents of the copies.

The supported forms all use a fresh stateless receiver in the spec assembly.
The wrapper must return the static calculation directly.

| Input described by the adapter | What the prover checks before the calculation |
| --- | --- |
| `ChainWithValues<T>(values, next, field)` | An acyclic chain copied into an integer array in order. |
| Two calls to `TreeWithLeaves<T>(values, left, right, field)` | Each tree supplies its own left-to-right leaf sequence using the stack traversal. |
| `BeforeSort(sorted, index)` as the second argument after the spells | The method clones that input, sorts the clone and forwards the original spells and threshold. |
| `RowsByEnd(starts, ends, points, groups, index)` | For rows with two integer entries, the method copies column one, calls `Array.Sort(ends, rows)`, then copies column zero and forwards the aligned columns. |

Give the spec a domain covering every possible prepared array. For
example, the sorted clone is distinct from the spells even if the original
arguments alias. Paired sorting preserves row multiplicity and allows any
order among equal keys. The sort cases rely on the framework contract for
ascending order and the corresponding permutation. As with the standalone
copy checks, assume sufficient memory for the inputs and copies.

The last arguments in the sort markers let a proof observe an arbitrary
index or record a certificate. In the proof build only, append
`Prove.Observation<int>(0)` to the calculation call for the index in
[Successful Pairs](../../examples/algorithms/SuccessfulPairs/Solution.cs).
For [intervals](../../examples/algorithms/MinimumArrows/Solution.cs), slots
0 and 1 are integer arrays for points and groups, and slot 2 is the index.
The reader checks the slot order and types. The calculation may read the
observed index only in `Prove.Invariant`. Using it to choose a branch or
a certificate entry would let each index see a different run. The reader
skips such projections. These markers throw at runtime.
Keep them out of Release and keep the public signature unchanged.

Use optimized builds with `PROOF` and `CONTRACTS_FULL`. In F#, preserve the
[adapter and helper calls](../../examples/algorithms/LeafSimilar/Proof.fs)
with `MethodImplOptions.NoInlining`. An unrecognized copy, extra operation
or argument mismatch leaves the projection unresolved.

## Ordered selection

Use a bounded input marker and compare the public answer with an
independent selection rule. Supply positive literal limits up to 100,000.
Each rule follows the optimized C# or F# method on a fresh stateless
receiver and checks its compiled loops and helpers.

```csharp
[Prove, NoThrow, NoOverflow]
static bool BestSelection(int[] values, int[] weights, int k)
{
    Prove.Assume(Prove.ScoredPairs(values, weights, k, 100000, 100000));
    return Prove.MaximumScore(values, weights, k, new Solution().MaxScore(values, weights, k));
}
```

- [Maximum Subsequence Score](../leetcode/proof-steps.md#maximum-subsequence-score)
  uses equal nonempty arrays. The limits bound their length and each
  nonnegative entry. Select exactly `k` distinct indices. Multiply the sum
  of the selected values by the least selected weight and maximize that
  product. The rule recognizes two clones, a paired sort, a backward scan
  and a minimum priority queue of values. The sum and score use Int64.
- [Total Cost to Hire K Workers](../leetcode/proof-steps.md#total-cost-to-hire-k-workers)
  uses `HiringWindow(costs, k, candidates, maxLength, maxCost)` and
  `HiringCost(costs, k, candidates, result)`. Costs are positive.
  Each hire takes the least cost from the first or last `candidates` live
  workers, breaking ties by original index. The rule follows two priority
  queues ordered by cost and index, their disjoint fills and the Int64 total.
  Both counts must lie between one and the array length.
- [Search Suggestions System](../leetcode/proof-steps.md#search-suggestions-system)
  uses `ProductSearch(products, word, maxProducts, maxWordLength)` and
  `PrefixSuggestions(products, word, result)`. Require a nonempty array
  of non-null strings and a nonempty word. Each row contains up to three
  matching products in ordinal order for the next nonempty prefix.
  The checker follows the in-place ordinal sort, the two shrinking endpoints
  and the copy into a fresh list per prefix. Sorting preserves multiplicity.

These rules use the standard behavior of array cloning and sorting,
priority queues, ordinal comparison and lists. They assume sufficient
memory. Other compiled forms can be skipped. Check the public verdict
even if the individual arithmetic checks pass.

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

When induction fails, the prover can run both methods from entry on
squares of side one and two to confirm a false return or a bad index.
Those small examples can only refute a claim. An inconclusive induction
leaves the proof open.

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

## Graph traversals

Use a static Boolean spec with one domain assumption and a direct comparison
against a graph query. For example, a key ring lists the rooms it unlocks.

```csharp
[Prove, NoThrow, NoOverflow]
static bool AllReachable(IList<IList<int>> edges)
{
    Prove.Assume(Prove.AdjacencyLists(edges, 1000));
    return new Solution().CanVisitAllRooms(edges) == Prove.ReachesAll(edges, 0);
}
```

The [F# solution](../../examples/algorithms/KeysAndRooms/Solution.fs) uses an
explicit stack and an indexed scan. Its [proof](../../examples/algorithms/KeysAndRooms/Proof.fs)
uses the same domain and reachability query.

The [paired examples](../leetcode/proof-steps.md#graphs) show the supported
optimized C# and F# implementations. Use a fresh stateless receiver, explicit
indexed loops, literal positive limits and a fresh worklist. The markers
throw at runtime. Compile them only into the proof assembly.

| Input assumption | Query | Supported implementation |
| --- | --- | --- |
| `AdjacencyLists(edges, maxVertices)` | `ReachesAll(edges, 0)` | Nonempty directed graph with valid zero-based endpoints. A stack or queue starts at zero. Count down on first visits. |
| `UndirectedMatrix(edges, maxVertices)` | `ComponentCount(edges)` | Nonempty square symmetric zero-one matrix. Scan every row of each component, counting fresh seeds. |
| `OrientedTree(n, edges, maxVertices)` | `ReversalsToRoot(n, edges, 0)` | A tree on vertices 0 through *n* − 1 with one direction per edge. Build both weighted adjacency entries and skip each parent on a stack traversal. |
| `Maze(grid, entrance, maxRows, maxColumns)` | `NearestBoundary(grid, entrance)` | Rectangular nonempty maze of dots and plus signs. Start at an open cell, use a flat visited array and exclude the entrance from the boundary test. |
| `SourceGrid(grid, maxRows, maxColumns)` | `CoverTime(grid)` | Nonempty rectangle of distinct row arrays. Count targets (1), enqueue all sources (2) and leave obstacles (0) untouched. Evaluate the query on the left of the equality before the in-place spread. |
| `RatioNetwork(edges, values, queries)` | `RatioAnswers(edges, values, queries, answers)` | One to twenty equations and one to twenty queries, each a pair of nonnull names. Supply one positive finite double at most 20 per equation. Pass the public call directly as the last argument. |

List counts and indexers must be stable and obey the usual collection
contracts. Both distance searches use a FIFO of row, column and distance
triples, with one move in each cardinal direction. A missing exit or
unreachable target gives −1. No targets gives cover time zero. The cover
query specifies the return value only.

The ratio graph uses ordinal names and assumes the exact stored values are
consistent along every path. Unknown names and disconnected pairs give −1.
The reader checks reciprocal insertion, first discovery, multiplication of
positive fractions and final rounding to nearest with ties to even.
This rule relies on the mathematical behavior of .NET collections,
`BigInteger`, `Math.ILogB` and `Math.ScaleB`. It does not analyze the
framework implementations or arbitrary floating-point expressions.

DotNetProve checks the compiled control flow, local uses, framework calls,
loop bounds and mark updates against the supported traversal shapes. It
then checks induction steps for closure under edges, worklist progress
and the result specific to the query. Limits must leave room for the
worklist. Unrecognized shapes, including missing directions or a push of
the wrong vertex, leave the proof unresolved. A failed induction step alone
does not establish a counterexample.
