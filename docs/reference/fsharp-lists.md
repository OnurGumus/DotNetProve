# F# lists

Use this page to look up what DotNetProve can check about an F# `list`: which
element types it accepts, which `List` functions it follows, and what happens
when list elements are mutable records. To learn how to write a list check, start
with [Check F# list pipelines](../topics/list-pipelines.md).

| You want to | Section |
| --- | --- |
| Know whether your element type is supported | [List element types](#list-element-types) |
| Use `forall`, `exists`, `map` or `fold` | [Predicates, maps and folds](#predicates-maps-and-folds) |
| Check what a filter keeps, or a total | [Filtering and induction](#filtering-and-induction) |
| Change records that sit in a list | [Mutable records in lists](#mutable-records-in-lists) |
| Map or filter with callbacks that write | [References in list callbacks](#references-in-list-callbacks) |
| Filter, test or search a list of records | [Filtering](#filtering-lists-of-records), [predicates](#checking-record-list-predicates), [first match](#finding-the-first-record) |

A list argument stands for every possible list: its length can be any
nonnegative `Int32`, and each index holds an unknown element. The docs call such
a value **symbolic**. Both specs below are proved for all of those lengths. You
don't choose a maximum number of elements to try.

```fsharp
[<Prove>]
let reverseTwice (xs: int list) =
    List.rev (List.rev xs) = xs

[<Prove>]
let filteredPositive (xs: int list) =
    xs |> List.filter (fun x -> x > 0) |> List.forall (fun x -> x > 0)
```

For lists of integral values, `=` checks equal lengths and equal values at every
valid index. This is structural equality: it compares contents.

## List element types

To check a list's length or emptiness, the prover can leave its elements
unread. For example, it can check that reversing a list of string pairs
preserves its length. Reading a pair requires separate support for the
element type.

| Element type | What you can do |
| --- | --- |
| Integers through 64 bits, enums, chars and bools | Everything in [basic operations](#basic-operations). |
| Strings | Check the length or read a string at a valid index. Without nullable annotations, an element can be null. With null checking enabled, use <code>(string &#124; null) list</code> to allow null elements. |
| F# reference records | Read a record at a valid index and use its fields. See [shared records](#shared-records). |
| Decimals, and two-case reference unions with one decimal per case | Read values and match the cases. See [records with nested lists](#records-with-nested-lists). |
| Immutable reference records with a list field alongside scalar or string fields | Read the fields. See [records with nested lists](#records-with-nested-lists). |

### Basic operations

Use `[]`, `::`, `@`, pattern matching, length, emptiness, indexing, head, tail,
`List.last` and `List.rev`. On an empty list, `List.tryHead` and `List.tryLast`
return `None`. `List.tryItem i` returns `None` for negative indices and for
indices at or beyond the length. A null element at a valid index gives
`Some null`.

- Use `List.exactlyOne` when the list must have length one. It throws
  `ArgumentException` for both empty and longer lists. `List.tryExactlyOne`
  returns `None` in those cases and `Some null` for `[null]`.
- Guard partial operations, the ones that throw for some lists. For example,
  check that a list isn't empty before you read its head.
- When adding elements, ensure the resulting length fits in `Int32`.

### Prefixes and suffixes

For `0 <= n && n <= xs.Length`, both `List.take n xs` and
`List.truncate n xs` return the first `n` elements. `List.skip n xs`
returns the remaining elements. Each element keeps its original identity.
The [string list specs](../../tests/text-results-fsharp/StringLists.fs)
check that appending the two parts gives back the original contents.

| Operation | Negative count | Count greater than the length |
| --- | --- | --- |
| `List.take` | Throws `ArgumentException` | Throws `InvalidOperationException` |
| `List.skip` | Returns the input | Throws `ArgumentOutOfRangeException` |
| `List.truncate` | Returns `[]` | Keeps all elements |

These operations need an indexed list. A symbolic filter can describe
which elements survive without knowing their positions in the result.

### Conditional yields

The [optional and candidates specs](../../tests/fsharp/ListComprehensions.fs)
check which values a list expression emits. In `candidates`, the first
record appears only when its count is positive. The second always appears.
The check uses `System.Object.ReferenceEquals` to verify the first and
last records even when the inputs refer to the same object.

When the F# compiler emits a local `ListCollector`, the prover follows
`Add` and `Close` for integers, characters, Booleans, strings and supported F#
reference records. The result preserves order, duplicates and record
identity. Each `Add` allocates a list node. `Close` returns the accumulated
list and resets the collector.

Use `yield!` to include an indexed F# list, such as `Option.toList value`.
The prover follows `AddMany` and `AddManyAndClose` on these lists. When
`value` is `Some (text + "x")`, the yielded string retains the suffix.
When it is `None`, the next yield occupies that position.
Arbitrary sequences and allocation checks on bulk yields remain unsupported.

Copying a collector with pending elements can share its mutable tail.
The prover skips such copies and updates inside loops checked by induction. A comprehension with a
`for` loop also requires support for its source and iteration.

For short loops, the prover checks whether another iteration or a
particular record choice is possible before merging paths. It drops
a path only if the solver proves it impossible. A timeout keeps the
path. This can still lead to a skipped check if an operation on that
path is unsupported. [CollectorLoops.fs](../../tests/fsharp/CollectorLoops.fs)
covers empty ranges, filtered singletons and `List.maxBy` on two records
with [floating-point tuple keys](fsharp.md#struct-tuples-and-record-equality).
If the first key contains a NaN in the deciding position, neither
`List.maxBy` nor `List.minBy` replaces that first element.

### Empty inputs to min, max and average

```fsharp
[<NoThrow>]
let guardedListMin (values: int list) =
    match values with
    | [] -> 0
    | _ -> List.min values
```

Without the match, `List.min []` throws `ArgumentException`. The
[empty-input tests](../../tests/fsharp/EmptyInputs.fs) check both paths.
Only return zero if it makes sense for your application. A caller that
guarantees a nonempty list can state `Contract.Requires(not values.IsEmpty)`.

In optimized builds, the prover recognizes the loops for `List.min`,
`List.max`, `List.minBy`, `List.maxBy` and `List.averageBy float` on
`int list` at any length. The same applies to [integer arrays](arrays-and-spans.md#empty-inputs).
For `minBy` and `maxBy`, use an inlined integer expression such as
`fun x -> x % 10`. The first item wins a tie, including when the key is
constant. The prover checks keys in order. If a key throws, later keys and
the code after the call are unreachable on that path.

When the loop fits within the loop limit, the prover evaluates the
floating-point additions in order. For an unbounded list it checks that
the average can be taken and leaves the numeric result unknown. A different
compiler loop or a more complex projection can still reach the loop limit.

The error message for an empty input comes from a localized resource.
The prover knows the message is non-null. If a possible failure depends
on its contents or identity, the check remains inconclusive.

### Shared records

For a list of supported F# reference records, a read at a valid index yields a
reference to the record at that position. This works for list inputs and for list
fields of F# reference records, including
[mutable records](#mutable-records-in-lists). List fields also support the
integral elements above.

For example, [`historyAt`](../../tests/immutability-fsharp/Frames.fs) proves that
a copy retains the same address and city at any valid index, even after a helper
updates a ledger.

- Different positions can hold the same record. An element can also be a
  separate argument or, for `(Rate | null) list`, null. In a counterexample,
  `rates[0] = rate` means the first element is the argument named `rate`.
- The [object limit](objects.md#following-object-references) applies to records
  followed during the proof. It does not bound the input list length.
- For lists of records, whole-list structural equality remains unsupported.
  Compare the fields you need at an arbitrary valid index or use
  [`List.forall` and `List.exists`](#checking-record-list-predicates).
- To return the first matching record, use
  [`List.tryFind` or `List.find`](#finding-the-first-record).
- For other immutable payloads such as nested lists, a record field can still
  supply its length and emptiness.

### Records with nested lists

An example is a person with a name and a list of incomes. See
[filtering records by a total](../topics/list-pipelines.md#filtering-records-by-a-total).

- Each list field can contain integral values, decimals or the two-case decimal
  unions from the table.
- A static F# proof can also take such a record with a list field directly, along
  with a union value of the list's element type.
- Use non-null records, lists and cases. Read the fields and match the cases
  explicitly.
- This model compares field values. It does not track the identities of records
  containing these nested lists, so it can't tell whether two of them are the
  same object.

## Predicates, maps and folds

A callback is a function you pass to a `List` function. A read-only (pure)
callback only computes a result and writes nothing. Most checks here need one.

[Automatic callback purity inference](../topics/side-effects.md#automatic-purity-inference-for-f-callbacks)
decides whether a callback is read-only, so you don't need to annotate it.

- It follows named F# helpers, closed instance methods and known function
  arguments.
- It accepts local assignments, forward branches, arithmetic and reads of fields
  or supported F# reference cells.
- Generic comparison helpers can be specialized at `int`.
- It requires an available body and rejects recursive cycles, open dispatch and
  unrecognized effects.
- Each invocation still runs the usual safety checks.

### Predicates and searches

`List.forall`, `List.exists` and LINQ `All` and `Any` on integral arrays and
`List<T>` use quantified checks: one check covers every element, at any length.

- Use pure predicates.
- The checks stop at the first decisive element. Filters visit every element.
- For optimized F# loops, the prover recognizes simple comparisons on the head
  followed by a step to the tail with the other arguments unchanged.
- A helper may receive a captured predicate.
- For integral and string lists, `List.tryFind` returns the earliest retained
  match or `None`. See also [record searches](#finding-the-first-record).
- On string lists, `List.contains` compares text, including nulls.
  `List.find` returns the first matching string itself and throws
  `KeyNotFoundException` if there is no match. For example, on `[null]`,
  `List.tryFind isNull` returns `Some null`.
- A `List.map` callback still runs when you only read the result's length.
  Handle null strings before reading their length. See the
  [string list checks](../../tests/text-results-fsharp/StringLists.fs).

### Comparing two lists

For `string list` and `int list`, `List.compareWith compare xs ys` returns
the result of the first unequal pair. If the common prefix covers the
shorter list, the shorter list comes first. Equal lists give zero.
Strings use ordinal comparison and null sorts before non-null text.
Test the sign of the result when checking order. For example, comparing
`["a"]` with `["z"]` gives a negative result that differs from `-1`.
When one string is a prefix of the other, the exact result for two
literals depends on the [target runtime](text-and-numbers.md#ordering-text).

The prover also recognizes a reversed `String.CompareOrdinal` and the
constant comparison `fun _ _ -> 0`, which compares only the lengths.
Comparers that capture mutable state remain unsupported.

### Copying lists to arrays

Use `Array.ofList` or `List.toArray` to read an indexed list as an array.
The prover tracks the length and values of integral, Boolean and character
elements. For supported reference records, the copy keeps the original
references in order. Writes, element addresses and comparisons of array
identity are unsupported.

For a list of lists, `groups |> List.map Array.ofList |> Array.ofList`
builds a jagged array. This also works with `List.toArray`. The mapper
must call the conversion directly. Every row is checked when the map
runs, even if the caller only reads the first one. Each array must fit
the runtime length limit and target address space.

The prover checks a known structure of up to 64 rows or a proved bound
of eight rows individually. For larger or symbolic lists, it checks
an arbitrary row for null and length limits. On 32-bit targets it also
bounds live storage using the largest possible row size times the row
count. When the total number of elements is known, the prover can
instead count the payload once and reserve a header for each row.
`unevenRows` and `twoLongRows` exercise this calculation for rows of
very different sizes. A loose bound can leave the proof unresolved.

See [PoolCopies.fs](../../tests/fsharp/PoolCopies.fs) for indexed reads,
a swapped element, a null row and a caught bounds exception.

### Maps

A [filter, map and fold pipeline](../topics/list-pipelines.md#checking-a-list-pipeline)
can use composed, read-only callbacks.

- A map over a filtered scalar list (one of plain values such as integers)
  preserves the selection and checks every retained element.
- For lists of non-null reference records with only `int` fields, a read-only map
  to `int` can feed a fold.
- A record mapper that generates a safety obligation leaves this check
  unresolved. For example, mapping `fun u -> 6 / u.Power` needs a check for
  division by zero.
- A later quantified scan of the projected heap records, the records a map
  produced, can also be unsupported.

[`List.map` and `List.forall2`](../topics/list-pipelines.md#comparing-a-list-before-and-after-a-map)
support position-by-position checks on unfiltered F# lists at any supported
length.

- A read-only map can use arithmetic, immutable record copies and nested updates
  to decimal union cases.
- The prover checks the entire map, including exceptions.
- A pair predicate stops at the first false pair and can encounter a length
  mismatch.
- Use simple inline predicates with optimized F# builds.
- Unrecognized compiler loops, callbacks with writes and nested pair predicates
  can be skipped.

### Grouping

For up to eight candidates the prover executes the key function once
per retained item in input order, including writes and exceptions.
Groups appear in order of first occurrence. Each group keeps duplicates
and the original order. For example, grouping `[3; 4; 3]` by parity and
taking `List.map snd` gives `[[3; 3]; [4]]`.

Keys can be integral values, Booleans, enums, packed F# struct records
with same-width integer fields and generated equality, or supported
reference tuples of those keys. Custom equality is unsupported.

For a list parameter of **arbitrary length**, use an identity key or
read a field or tuple of fields directly from non-null F# records.
The prover can check that the result is empty exactly when the input
is empty, has at most as many groups as inputs, and retains the first
input at the head of the first group. At arbitrary valid indices it
can check that groups are nonempty, have distinct keys, and contain
only members matching their key at grouping time. `List.map snd` keeps
these group sizes and members available.

These facts do not describe every position in every group. If they
cannot establish a claim, the prover can retry a Boolean spec with
short inputs to find a concrete counterexample. Only a failure can
come from this retry. Otherwise the claim stays open. Larger literal
lists and projections that may throw or write still require the exact
model and can be skipped.

For a helper returning a list of lists, state the outer length and
emptiness separately from the bounds on individual rows. In
[LongGroups.fs](../../tests/fsharp/LongGroups.fs), `partition` promises

```fsharp
Contract.Ensures(Contract.ForAll(0, Contract.Result<int list list>().Length, fun i ->
    let row = Contract.Result<int list list>().[i]
    row.Length > 0 && row.Length <= xs.Length))
```

The caller `partitionMember` can use this fact at any valid index.
An outer count alone leaves a row potentially null or empty. The
prover tracks each returned row's null status and length independently.

### Comparing references in a returned row

For lists of supported reference records, use `obj.ReferenceEquals`
to check identity at a valid row and column. In
[RowIdentity.fs](../../tests/fsharp/RowIdentity.fs), `sameCell` saves
one row and compares an element with a second read through the result.
The comparison can be written as a helper for reference records.

```fsharp
let samePosition<'T when 'T : not struct> (rows: 'T list list) (i: int) (j: int) =
    if i < 0 || i >= rows.Length || j < 0 || j >= rows[i].Length then true else
    let row = rows[i]
    obj.ReferenceEquals(row[j], rows[i][j])
```

The identity belongs to one return value and both indices. Different
positions may hold the same object. Two results with equal row lengths
may contain different objects. When the producer must return a specific
object, include that comparison in its postcondition, as in `singleton`.
The prover checks the producer before accepting the caller's proof.

A row length guarantee alone leaves the elements' identities unknown.
A comparison that depends on which objects the producer selected can
remain inconclusive. This model supports identity checks only. Reading
record fields, storing a reference into an object field and reading
scalar elements through these row contracts remain unsupported.

### Total number of grouped elements

In [RowTotals.fs](../../tests/fsharp/RowTotals.fs), the helper `rowTotal`
sums row lengths using a 64-bit accumulator. Keep the loop in a separate
helper so it stays outside the contract block.

```fsharp
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
let rowTotal (rows: int list list) =
    List.sumBy (fun (row: int list) -> int64 row.Length) rows
```

The producer `grouped` calls `List.groupBy` followed by `List.map snd`.
Each input position contributes once, even for duplicate values. Its
postcondition `Contract.Ensures(rowTotal (Contract.Result<int list list>()) = int64 xs.Length)`
lets `caller` prove the total without inspecting the grouping key.
This says nothing about which individual values occur in each row.

The prover recognizes the optimized checked addition starting at zero.
It checks that each row is non-null. On a normal return, even the
product of two maximum nonnegative Int32 lengths fits in Int64.
In `missingTotal` the producer only guarantees row and group bounds.
An inconclusive sum remains unresolved.

### Preserving object references when grouping

Two equal-sized groups can still lose an item. For example, replacing
`[a; b]` with `[[a; a]]` preserves the total. When `a` and `b` are
distinct objects, this replacement fails the following check even if
the objects have identical fields.

In [GroupReferences.fs](../../tests/fsharp/GroupReferences.fs),
`partition` groups reference records by a field and returns the rows
with `List.map snd`. Its postcondition is

```fsharp
Contract.Ensures(Prove.SameReferencesInGroups(xs, Contract.Result<Part list list>()))
```

The caller checks `Prove.SameReferencesInGroups(xs, partition xs)`.
The predicate counts each reference as many times as it occurs in the
input. It ignores order and group boundaries. An empty row is allowed.
A null element counts like any other reference. A null source, outer
list or row makes the predicate false.

For supported key projections, the prover tracks the source of
`List.groupBy` followed by `List.map snd` at any input length.
Callers need a checked postcondition connecting that source and result.
For other small lists of supported reference records the prover can
compare the counts directly with at most eight entries per list.
Keep separate checks for group keys, order and nonempty rows.

### Folds

[List.fold and List.foldBack](../topics/list-pipelines.md) accept an explicit
seed (the starting value) and a known folder (the function applied at each step).

- The same rules apply to `Array.fold` and `Array.foldBack`.
- A helper can take the folder as a parameter or capture a predicate that the
  folder calls.
- For induction each callback must be read-only. Induction is how the prover
  covers long lists: it checks the seed, then one arbitrary step.
- Some compiler-generated adapters remain unsupported.

### Using a filtered list

- A filtered list can feed a map, a fold, another filter, a predicate or a
  reversal.
- Appending filtered lists requires their combined source lengths to fit in
  `Int32`.
- A filtered singleton supports `List.isEmpty`.
- General filtered lengths and indexing are unsupported. Lists of records have
  [their own rules](#filtering-lists-of-records).

### Replaying a failure

[Replay](../topics/replay.md#f-list-counterexamples) runs your code on a
counterexample. It can reconstruct complete short F# lists including records with
nested decimal unions. Other non-null functional inputs remain unsupported.

## Filtering and induction

[Prove.IsFilterOf](../topics/list-pipelines.md#checking-an-exact-filter) checks
the complete F# result, including order and duplicates.
[Prove.IsSubsequenceOf](../topics/list-pipelines.md#raising-a-filter-cutoff)
allows extra elements while preserving the order and multiplicity of required
values. Multiplicity is how many times a value occurs.

| Comparison | Supported lengths |
| --- | --- |
| Filters of the same input, when equal values give the same decisions | Every length. |
| Separate lists, and predicates testing string identity | Underlying lengths of at most eight, with supported element comparisons. |

- Use pure predicates and standard structural equality.
- Custom equality, reference equality on records and floating-point fields are
  unsupported.

### Totals of a nested list

An optimized nested `List.forall` can bound the decimal amounts in a record's
list field, as in the
[income filter](../topics/list-pipelines.md#filtering-records-by-a-total).

- A safe per-item bound lets the prover check optimized `List.sumBy` and additive
  `List.fold` loops with a zero seed at every list length.
- It can infer nonnegativity and bounds proportional to the length from
  whole-number limits.
- Prepending one safe nonnegative amount to a record's list preserves or
  increases its total if the new length fits in `Int32`.
- Up to eight items can be evaluated exactly.
- Other nested collection predicates are unsupported.

### Recursive functions

[List induction](../topics/recursion.md#f-list-induction) supports recursive
contracts, including list-valued results. A single list can supply the
termination measure, a number that gets smaller on every call. Here that is the
list's length.

See the [F# cases](../../tests/fsharp/Functional.fs) and [LINQ cases](../../tests/csharp/Quantifiers.cs).

## Mutable records in lists

An F# list fixes which reference each position holds. You can still change a
mutable field through that reference. Two positions can hold the same account, so
a write through one shows up in the other:

```fsharp no-check reason="Excerpt from tests/immutability-fsharp/MutableLists.fs"
[<ProveFails("returns false")>]
let positionsAlias (accounts: Account list) =
    Prove.Assume(accounts.Length = 2)
    let before = accounts.[1].Balance
    accounts.Head.Balance <- before + 1
    accounts.[1].Balance = before
```

The [counterexample](../../tests/immutability-fsharp/MutableLists.fs) shows
`accounts[1] = Account#1` and `accounts[0] = Account#1`. Both positions name one
object. In the same way, after `accounts.[i].Balance <- 7`, the balance at `j` is
also 7 whenever `obj.ReferenceEquals(accounts.[i], accounts.[j])` holds. The
indices can be different.

The same account can appear in two lists or as a separate argument.
[`listUpdate` and `otherList`](../../tests/immutability-fsharp/MutableLists.fs)
check arbitrary valid indices. The prover follows only the references the proof
reads. The list length can be symbolic, and the
[64-element limit for ordered callbacks](#known-length-of-up-to-64) does not
apply to these reads and writes.

### Helpers with contracts

For a contracted helper, the prover can follow a returned element or a scalar
write through the head, a constant index or an integer argument.

- In [`listFrame`](../../tests/immutability-fsharp/MutableLists.fs), the caller
  knows that `postAt` keeps the tag unchanged even though the contract only
  specifies the new balance.
- A computed index such as `accounts.Length - 1` can force the caller to forget
  which fields were preserved. The helper's own proof still checks the access and
  its bounds.

A contract can specify the length of a returned list without describing the
identities of its elements. In
[`wrappedLength` and `sharedChild`](../../tests/immutability-fsharp/ListBoundaries.fs),
the caller proves the length is one. The prover skips reading a record with
nested object references from that symbolic result. A fresh wrapper can still
hold the very child the caller passed in.

### Null elements

When a contracted helper expects a list of non-null records, the caller must
establish that every element is non-null. The same check applies when storing a
list in a field with that element type.

In [`nullTail`](../../tests/immutability-fsharp/ListBoundaries.fs), the helper
reads only the head, but the second element violates its input assumption. The
check fails with `passes a list with a null element`. Use `(Leaf | null) list`
when null elements are valid.

### Limits for mutable elements

- Mutable elements must be sealed, non-generic F# reference records with
  supported fields and no object invariant.
- The input support does not extend to arbitrary list-valued contract results
  containing mutable records.
- Handle empty lists and nullable elements explicitly.

## References in list callbacks

This section is about `List.map` and `List.filter` when the elements are objects
and the callback may write to them. What the prover can do depends on whether it
knows the list's length.

### Known length of up to 64

The prover runs the compiled F# callback once per element in order. The values and
their identities can still be symbolic. In
[`mappedCopies`](../../tests/immutability-fsharp/ListOwnership.fs), the callback
returns a new record each time:

```fsharp no-check reason="Excerpt from tests/immutability-fsharp/ListOwnership.fs"
[<Prove>]
let mappedCopies (a: Account) =
    let before = a.Balance
    let copies = [a; a] |> List.map freshAccount
    copies.Head.Balance <- before + 1
    a.Balance = before && copies.[1].Balance = before &&
    not (obj.ReferenceEquals(copies.Head, copies.[1]))
```

`[a; a] |> List.map freshAccount` produces two independent accounts, so writing to
the first copy leaves the second alone. With `List.map id`, both positions still
refer to `a`. Writing through the first result changes what the second one sees.

`List.filter` remembers which elements passed when the predicate ran:

- Changing an account's tag later can change the value you read through a
  retained reference. It cannot remove that account from the result.
- The prover can check the filtered length, index the result and run another map
  or filter on the retained elements.
- In [`guardedMap`](../../tests/immutability-fsharp/ListOwnership.fs), filtering
  out a zero tag prevents both a division by zero and a write to that account.

### Any length

- The prover recognizes a compiled map callback that returns its argument or a
  captured sealed object and does nothing else. In
  [`capturedAt`](../../tests/immutability-fsharp/ListOwnership.fs), every valid
  index names the same account. This shortcut excludes callbacks with writes or
  additional operations.
- Other maps need a known list length within the limit of 64. The prover never
  truncates a longer list.
- For integral lists of arbitrary length, a supported read-only filter uses a
  quantified predicate. Its result cannot be indexed or measured.

## Filtering lists of records

The prover can check `List.filter` at any input length for a list parameter or an
F# reference record field such as `portfolio.Accounts`. The elements must be
non-null F# records.

You can check `Length`, guard `Head` with `IsEmpty`, read a valid index or filter
the result again. The result keeps the original order, including repeated
references.

### A filter is a snapshot

The result holds the elements that passed when the filter ran.
[`filterAgain`](../../tests/immutability-fsharp/RecordFilters.fs) filters, changes
the only account, and filters again:

```fsharp no-check reason="Excerpt from tests/immutability-fsharp/RecordFilters.fs"
[<Prove>]
let filterAgain (accounts: Account list) =
    Prove.Assume(accounts.Length = 1)
    let before = accounts |> List.filter (fun x -> x.Tag > 0)
    let first = accounts.Head
    let old = first.Tag
    first.Tag <- 0
    let after = accounts |> List.filter (fun x -> x.Tag > 0)
    after.IsEmpty && (before.IsEmpty = (old <= 0)) &&
    (before.IsEmpty || before.Head.Tag = 0)
```

If the original tag was positive, the first result still contains that account
and reading its tag yields zero. Running the same filter again gives an empty
list.

### Lists in mutable fields

A `let` binding keeps the list it read, even if a mutable field later holds a
different list. In
[`portfolioBranch`](../../tests/immutability-fsharp/FieldFilters.fs), the original
account has a positive tag and its replacement has a zero tag. Filtering the field
for positive tags gives an empty list exactly when the caller replaces the field.
The saved list still holds the original account.

You can assign an input list, another tracked field, a supported filter result or
`[]` to the field. In
[`savedFilter`](../../tests/immutability-fsharp/FieldFilters.fs), writing the
result back to the field keeps the first matching account. Changing that account
through an earlier reference affects the next filter. If a call can replace the
list with an unknown value, the prover can skip the filter.

### Supported filter conditions

- Use a direct Boolean field or a comparison of a 32-bit integer field with a
  constant or captured threshold.
- A captured Boolean can also select all or none of the input.
- The prover checks the compiled callback.
- This support excludes nullable elements, writes, calls and arithmetic that
  could throw.

### Counterexamples to replay first

The prover counts matches up to each position the proof reads. It bounds the
number of matches between those positions by the size of the gap. This can produce
a counterexample that depends on unexamined elements. Replay such a case with a
concrete list before treating it as a bug.

## Checking record list predicates

Use `List.forall` to check every record or `List.exists` to look for a match. Both
work on arbitrary-length F# list parameters, record fields and
[filtered lists](#filtering-lists-of-records).

```fsharp no-check reason="Excerpt from tests/immutability-fsharp/RecordQuantifiers.fs"
[<Prove>]
let recordAllAt (accounts: Account list) minimum i =
    let all = List.forall (fun x -> x.Tag >= minimum) accounts
    if all && 0 <= i && i < accounts.Length then accounts.[i].Tag >= minimum
    else true
```

In [`recordAllAt`](../../tests/immutability-fsharp/RecordQuantifiers.fs), a true
`List.forall` establishes the bound for any valid index.

- Conversely, reading one account above the threshold is enough to prove
  `List.exists (fun x -> x.Tag > minimum) accounts`.
- Filtering with the same test yields a nonempty list exactly when `List.exists`
  returns true.
- On an empty list `List.forall` returns true and `List.exists` returns false.

### Results saved before a write

A saved Boolean describes the fields when the scan ran. In
[`recordAllBeforeWrite`](../../tests/immutability-fsharp/RecordQuantifiers.fs),
the original result still describes the old tag after a write sets it to zero. A
new scan sees zero and rejects the list.

For a failing check, `accounts[0].Tag at scan = 0` identifies the field value the
predicate saw.

### Supported record predicates

- Use non-null record elements and a direct Boolean field or simple comparisons
  of 32-bit integer fields, constants and captured values.
- A direct list parameter with non-null records also supports read-only
  comparisons of nested fields, including 64-bit bounds in struct fields.
  See [scanAllEnabled and scanBound](../../tests/fsharp/ScanAndRatio.fs).
- The prover recognizes direct F# calls and some optimized tail-recursive loops.
  For an existential search, the empty case must return false. Each step must
  return true or advance to exactly the tail with every captured value unchanged.
  A universal search reverses the two Boolean results. This rule applies to
  every list length. Changing a threshold between steps invalidates the rule,
  as the two-element counterexample in `scanMoving` demonstrates.
- Predicates that write or can throw are outside this model.
- The prover checks a matching position for a true `List.exists` and a violating
  position for a false `List.forall`.
- The [object limit](objects.md#following-object-references) still applies to
  records followed in the proof.

## Finding the first record

| Function | On a match | If nothing matches |
| --- | --- | --- |
| `List.tryFind` | `Some` with the first matching reference | `None` |
| `List.find` | The same reference | Throws `KeyNotFoundException` |

To show that `List.find` can't throw, use
[`List.exists` with the same predicate](../../tests/immutability-fsharp/RecordFind.fs)
to establish that a match exists. The list and relevant fields must stay unchanged
until the search:

```fsharp no-check reason="Excerpt from tests/immutability-fsharp/RecordFind.fs"
[<Prove>]
let findGuarded (portfolio: Portfolio) minimum =
    let accounts = portfolio.Accounts
    if List.exists (fun a -> a.Tag > minimum) accounts then
        let found = List.find (fun a -> a.Tag > minimum) accounts
        found.Tag > minimum
    else true
```

### Searching again after a write

In [`findAgain`](../../tests/immutability-fsharp/RecordFind.fs), both entries
start with a tag of 1.

1. The first search selects the head.
2. The caller sets the head's tag to zero, and the saved reference sees zero.
3. A new search for a tag of 1 selects the second account if it is distinct. If
   both positions refer to the same account, the new search returns `None`.

### Limits and exceptions

- The [same predicate restrictions](#checking-record-list-predicates) apply to
  searches over arbitrary-length inputs, record fields and filtered lists.
- For literals and locally constructed lists with up to 64 known positions, the
  prover checks candidates in order.
- Ignoring the result of `List.find` still leaves the exception to handle. A
  caller can catch `KeyNotFoundException`, allow it with `Throws`, or use
  `MustThrow` to
  [check that a search always fails](../../tests/immutability-fsharp/ListBoundaries.fs).
