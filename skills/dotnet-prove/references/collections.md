# Records, collections and F# patterns

## Collection parameters and foreach

For a method taking `IEnumerable<T>`, `ICollection<T>`, `IList<T>`, `ISet<T>`,
`IDictionary<TKey, TValue>` or a read-only interface, see
[collection interfaces](https://onurgumus.github.io/DotNetProve/reference/collections.html#collection-interfaces).
A proof is `conditional` on standard .NET collection behavior. Report that assumption.

- State rules about all items with `Contract.ForAll(items, x => ...)` in `Requires` and
  `Ensures`. A `foreach` then [needs no invariant for them](https://onurgumus.github.io/DotNetProve/topics/loops.html#looping-over-a-collection).
- Two items can be the same object. If starting every car fails on a repeated car, ask which
  rule is intended. Take an `ISet<Car>`, skip a running car, or require different
  cars with nested `Contract.ForAll` ranges and `ReferenceEquals`.
- Before a write, require `!items.IsReadOnly`. An array is an `IList<T>` whose `Add` throws.
- After `ICollection<T>.Add`, the count can stay the same, because a set can already hold the
  item. Use `IList<T>` or require `!items.Contains(item)`.
- Check every dictionary entry through `Keys`. Keys are unique, but two keys can have the same
  value.
- Two parameters can be the same collection. Test an edit of one while reading the other.
- `Values`, key and value pairs, LINQ queries as the source of a loop, and element classes that
  are not sealed are unsupported. So is an element class with a `string`, nullable or object
  field. One such field skips the check, so report it as unchecked.

## Immutable collections

`ImmutableList`, `ImmutableArray`, `ImmutableDictionary` and `ImmutableHashSet` are modelled without
assumptions. See [supported members and limits](https://onurgumus.github.io/DotNetProve/reference/collections.html#immutable-collections).

- Every change returns a new collection. State the new count and item with `Contract.Result<T>()`, so
  that a dropped result fails.
- For an `ImmutableArray<T>` parameter or field, require `!items.IsDefault`.
- Put `[DefaultComparer]` on dictionary and set parameters when callers use the default comparer.
  Report that as a condition on callers. Without it the check is skipped.
- Bound the count before `Add`, for example `items.Count < 100`.
- Dictionaries and sets in fields, loops over them, builders, sorted types and members taking a lambda
  are unsupported.

## Record arrays

For arrays of records with [nullable checking](https://onurgumus.github.io/DotNetProve/reference/types-and-nullability.html#nullable-annotations)
enabled, use `Line[]` for inputs with every slot filled. Use `Line?[]` in C#
or `(Line | null)[]` in F# when missing lines are allowed. Check callers and
writes through aliases. A new reference array starts with null slots.
For [record arrays held in fields](https://onurgumus.github.io/DotNetProve/reference/arrays-and-spans.html#records-in-array-slots),
check for null elements on input objects even when the field declares `Line[]`.
Two fields can share an array with each other or with a parameter.
A sealed record in an array can carry a reference to another object when the
check only reads other fields, such as coordinates. Reading that reference
or comparing its identity remains unsupported. Test the branch that can
reach the reference as well as the one that cannot.

For a small fixed-length array of structs, check both native widths. On the
32-bit CLR the prover can bound [allocation size even with unknown padding](https://onurgumus.github.io/DotNetProve/reference/arrays-and-spans.html#reference-and-struct-arrays).
An unresolved size check does not establish an allocation failure.

For a `List<string>` parameter, check null items and two arguments that alias
before relying on a count after `Add`. Other reference lists can support
`Count` alone. For a local scalar `ArraySegment<T>`, bound indices by the
segment count and check writes against the source array at `Offset + i`.
A read-only F# `List.map` can preserve length when it builds immutable
records with option or fieldless union fields.

## F# record builders

For a fresh `ResizeArray<Record>`, use a sealed F# reference record with
getter-only numeric fields or plain numeric structs and no type invariant.
Check `Count`, indexed reads and writes, `Add`, `Insert`, `RemoveAt` and
`Clear`. A `List.ofSeq` or `Seq.toList` snapshot keeps the original order
and object identities. Use `System.Object.ReferenceEquals` to check aliases.
Incoming builders, mutable records and `Contains` are unsupported.
See [F# record builders](https://onurgumus.github.io/DotNetProve/reference/collections.html#f-record-builders).

## Conditional writes to a list of structs

For a fresh [`ResizeArray` or `List<T>` of structs](https://onurgumus.github.io/DotNetProve/reference/collections.html#numeric-lists),
keep the original conditional writes and check both the count and the values
read by the caller. The prover can split the cases automatically. Include
empty output, a single element and multiple elements whenever reachable.
Keep legal alternatives to a constant factor in the proof domain.

## F# active patterns and Choice

For [F# active patterns and Choice](https://onurgumus.github.io/DotNetProve/reference/fsharp.html#f-active-patterns-and-choice),
match the actual pattern and check each branch against the original input.
For `Null` and `NonNull` on a `string | null`, keep both null and empty text
in the domain when checking a length guard.
Include a boundary that distinguishes adjacent cases. Check the payload
as well as the case. For nested `Choice` values, follow the selected case
at each level. Use `=` for contents and `obj.ReferenceEquals` for identity.
For a `[<ReferenceEquality>]` record, even `=` needs object identity.
The array model retains only the record's fields and nullness, so a
choice comparison that needs that identity remains unresolved.
Check whether two choices share a mutable record payload, even when the
choices themselves are distinct. For `StateMachine`, use a pure initializer
for a choice state and observe an outer command case such as `"Choice1Of2"`.
Check acceptance separately. Workflow record payloads inside choices must
be immutable. Replay the selected payload at each level, reusing nested
choices with matching identity labels even when their outer commands are
distinct. A skipped pattern body or unsupported custom equality leaves the
claim unresolved.

## Records and aliases

For [F# records with option or Result fields](https://onurgumus.github.io/DotNetProve/how-to/check-managers.html),
match every case. Compare stable IDs when distinct objects can represent
the same person. Keep rejection cases in the proof domain. A check of a
direct relationship leaves longer cycles open.

For fieldless unions with generated equality, compare `Ok` and `Error` values
directly with `=` or `<>`. Both the case and active payload must match.

For [nested Result payloads](https://onurgumus.github.io/DotNetProve/reference/fsharp.html#options-and-results-in-fields),
check `Ok None`, `Ok (Some value)` and `Error errors` separately. For an
error list, check its shape and the relevant fields of each record.
For tuple, fieldless union and optional union payloads, check the returned
case and only the fields promised by the postcondition. A tuple can
contain options and reference records. Test the `None` branch separately
when a promise applies only to `Some`.
For a record payload, pass `Contract.Result<Result<Order,string>>()` to
a helper that matches both arms. Test the promised field at a caller.

For a [string list input](https://onurgumus.github.io/DotNetProve/reference/fsharp-lists.html#list-element-types),
check `List.length` directly. Without nullable annotations, allow for a null
string when reading an element. `List.tryItem 0` returns `None` for an empty
list and `Some null` for `[null]`. Check negative and past-end indices too.
For `List.tryExactlyOne`, distinguish a singleton from both empty and
longer lists. For [prefixes and suffixes](https://onurgumus.github.io/DotNetProve/reference/fsharp-lists.html#prefixes-and-suffixes),
check counts below zero, at zero, at the length and beyond it.
`List.truncate` clamps both ends. `List.skip` accepts negative counts
and throws past the end. `List.take` throws at either extreme.
For `List.tryFind`, check the first matching element and the no-match case.
Use `List.contains` for text equality and `obj.ReferenceEquals` for identity.
Length and emptiness can work even when reading the element type is
unsupported, for example on a list of string pairs. A map still evaluates
its callback before returning the list.

For [list comparisons](https://onurgumus.github.io/DotNetProve/reference/fsharp-lists.html#comparing-two-lists),
check the first difference and a common prefix ending in the shorter
list. Compare the sign for ordering. A string difference can have a
magnitude greater than one.

For a contracted list return, check the list and its elements separately.
Use `(string | null) list` if a missing message is valid.
Use field predicates for record lists. For a mutable `Result` field,
check both replacement of the list through an alias and changes to a
shared record in the list. A skipped comparison of nested
payloads with custom equality leaves the property unresolved.
For [nullable value types](https://onurgumus.github.io/DotNetProve/reference/types-and-nullability.html#nullable-value-types),
include both missing and present default values. Guard `Value` with
`HasValue` or check the expected `InvalidOperationException`.

Use `obj.ReferenceEquals(before.Next, after.Current)` to check that a
transition transfers the same F# `option` object. Two `None` values match.
Wrapping the same payload in a new `Some` changes identity. To check the
identity of the payload alone, pattern match first and compare the contents
with `obj.ReferenceEquals`.

For [immutable records across calls](https://onurgumus.github.io/DotNetProve/reference/objects.html#preserving-immutable-data-across-calls),
check the original and updated values separately. Include a case with a
shared mutable child when testing preservation. For a
[list of F# records](https://onurgumus.github.io/DotNetProve/reference/fsharp-lists.html),
check the length and compare the relevant fields at an arbitrary valid
index. Handle the empty list separately. Use `obj.ReferenceEquals` for
identity. Two positions can refer to the same record. Check non-null
elements at every position when passing a list to a contracted helper
or storing it in a field. A fresh list element can share a caller's child.
A skipped result leaves that identity question open. Whole-list structural
equality of records remains unsupported.

For [mutable records in lists](https://onurgumus.github.io/DotNetProve/reference/fsharp-lists.html#mutable-records-in-lists),
check a write at one index and a read at another. Distinct indices can
hold the same object, even across two lists. Include a direct argument
that aliases an element. For a contracted helper, check an untouched
field and test a caller that would fail if it missed the write.

For [F# list callbacks](https://onurgumus.github.io/DotNetProve/reference/fsharp-lists.html#references-in-list-callbacks),
test repeated references and distinct inputs. Check filter membership
before changing the field that determined it. Check writes to captured
state in callback order. The ordered model handles known lengths up to
64. For arbitrary lengths, a map can forward its argument or a captured
sealed object. Report the scope of the proof.

For [record filters](https://onurgumus.github.io/DotNetProve/reference/fsharp-lists.html#filtering-lists-of-records)
on arbitrary-length F# list parameters or record fields, use non-null
elements and simple field tests. Compare the saved result with a second
filter after a write through an alias. For a mutable list field, save the
original list with `let` and check both branches of a conditional replacement.
Replay counterexamples that depend on how many unread
elements passed the predicate.

For [`List.forall` and `List.exists` on records](https://onurgumus.github.io/DotNetProve/reference/fsharp-lists.html#checking-record-list-predicates),
use read-only field tests over non-null elements. A list parameter can
also use nested struct fields. For a tail-recursive scan, keep captures
unchanged and recurse on exactly the tail. Check the empty case and a
decisive element at an arbitrary valid index. If an alias can write,
compare the saved Boolean with a fresh scan. A field value marked
`at scan` describes what the predicate saw at that point in the method.

For [F# record searches](https://onurgumus.github.io/DotNetProve/reference/fsharp-lists.html#finding-the-first-record),
test two distinct matches and check the first with `obj.ReferenceEquals`.
Include a repeated reference and search again after a write. Check the
`None` path for `List.tryFind`. For `List.find`, prove a match still exists
at the call, especially if an alias can write after an earlier guard.
If a miss is intended, check the `KeyNotFoundException` path.

For an F# `let` binding or a read-only view, check whether an alias can still change the data. A string
has stable UTF-16 contents. A read-only span over a character array can
observe writes to that array. For local or returned `IList<T>` and
`IReadOnlyList<T>` views of whole scalar arrays or exact lists, check the
current `Count` and elements after an alias writes. For a returned
[`IList<IList<int>>`](https://onurgumus.github.io/DotNetProve/leetcode/find-the-difference-of-two-arrays.html)
backed by a fresh `IList<int>[]`, use constant outer indices and check the
row counts and contents separately. Known views can pass through helpers.
An invalid array
index through either interface throws `ArgumentOutOfRangeException`. Direct indexing
throws `IndexOutOfRangeException`. When testing a selected reference, include
the case where both choices name the same object. For a captured F#
`let mutable`, check what the closure sees after reassignment.

For [inferred field writes](https://onurgumus.github.io/DotNetProve/reference/objects.html#inferring-field-writes-across-calls),
test callers with distinct and shared arguments. For a nested write like
`holder.Account.Balance`, check whether two holders share the same account
or another argument names it. Distinct holders can share mutable state.
Check both sides of a conditional write. Save the guard before the call if the helper can change
it. Check that the field stays unchanged on the path that skips the write.
Use a postcondition when the caller needs the new value after a write.

## Copies and borrowed results

Use the [ownership guide](https://onurgumus.github.io/DotNetProve/how-to/check-ownership.html)
to check a copy in C# or F#. Save the original field value before editing
the copy. A saved reference can observe the same edit.

For [fresh and borrowed results](https://onurgumus.github.io/DotNetProve/reference/objects.html#fresh-and-borrowed-results),
call a factory twice and check whether changing one result affects the
other or the input. For a borrowed result, check the original after
writing through the alias. A stable F# `let` alone says nothing about
exclusive access. Check both paths if the helper can return either kind.
For a nested copy, compare child identities and write through one child.
An F# record update can copy a mutable child reference unchanged. Test
whether two fields of the result can share the same new child too.
If a factory replaces a child, save the old reference and check writes
through both references. Include the path that skips the replacement
and a case where the receiver might belong to the caller.
If a helper stores its result in a caller's field, compare identities
and check that a write through the result is visible through the field.
Keep the old child too and check whether it still shares that write.
For a [conditional assignment](https://onurgumus.github.io/DotNetProve/reference/objects.html#when-a-helper-can-skip-the-assignment),
check that the field keeps its original reference when the helper skips
the store. Include a case where both references already name one object.
For [successive assignments](https://onurgumus.github.io/DotNetProve/reference/objects.html#reading-between-reference-assignments),
check the reference saved between writes as well as the final fields.
Pass the same receiver twice to test whether the second write overwrites
the first through another argument.
For [reference and scalar writes](https://onurgumus.github.io/DotNetProve/reference/objects.html#combining-reference-and-scalar-writes),
check which child each write reaches before and after replacement.
Test both shared and distinct children. Use a postcondition for the
new scalar value when the caller needs it.

## F# grouping and array copies

For `List.groupBy`, check the key, first occurrence order and order inside
each group. Include equal keys and repeated items. A tuple can combine
integral values, flags and packed struct records with generated equality.
For an arbitrary-length input list, use identity or direct field
projections on non-null records. Pick arbitrary valid group and member
indices to check matching keys. Check count bounds and empty inputs
separately. For list-of-list returns, use `Contract.ForAll` in
`Contract.Ensures` to give bounds on every row length. Check the caller
at an arbitrary valid index. The outer count alone permits null or
empty rows. For reference records, compare valid positions using
`obj.ReferenceEquals`. The same returned row and column preserve identity.
Different positions can alias. Check that a producer returning a particular
input object promises its identity. Field reads through this model remain
unsupported. See [Comparing references in a returned row](https://onurgumus.github.io/DotNetProve/reference/fsharp-lists.html#comparing-references-in-a-returned-row).

For the total after `List.groupBy` and `List.map snd`, use a separate
non-inlined helper with `List.sumBy (fun (row: int list) -> int64 row.Length) rows`.
Check it in `Ensures` against the input length converted to Int64.
Keep the row bounds too. The total alone cannot establish membership.

For reference records, use `Prove.SameReferencesInGroups(xs, rows)`
to check that every object occurs as often as in the input. Use it in
the producer's `Ensures` and check it again on the same input and result
in a caller. Try replacing one item with a different object with equal
fields. Check keys, order and nonempty rows separately. See
[Preserving object references](https://onurgumus.github.io/DotNetProve/reference/fsharp-lists.html#preserving-object-references-when-grouping).

Exact execution of the key function needs at most eight candidates.
Keep larger input domains intact. A short retry can find a counterexample
but cannot prove a general claim. Report an inconclusive grouping as open.

For `int list[]` or arrays of lists of packed integer structs, distinguish
an uninitialized null slot from `[]`. Check whether two incoming arrays
can alias. For a copy of a numeric array, write to the result of
`Array.copy` and check the original element against its saved value.

## Lists and transformations

For [conditional yields](https://onurgumus.github.io/DotNetProve/reference/fsharp-lists.html#conditional-yields),
check length and order, including the path where every condition is false.
Local F# list collectors support integral values, strings and supported reference
records. Use `yield!` for indexed F# lists such as `Option.toList value`.
For a computed string in `Some`, check the yielded characters as well as
the length. Check the next element's position on the `None` path.
Check record identity with `System.Object.ReferenceEquals`. Copies after
an add and before closing, arbitrary sequences, allocation checks on
bulk yields and collector updates in inductive loops remain unsupported.

For short comprehensions followed by a selector, check the empty,
singleton and multiple-element cases separately. A singleton can avoid
comparing keys. Include a reachable second element to exercise comparison.
For [tuple keys](https://onurgumus.github.io/DotNetProve/reference/fsharp.html#struct-tuples-and-record-equality)
with `float` or `float32`, check a later item breaking a signed-zero tie
and a NaN at the deciding position. F# relational operators treat NaN
as unordered. Avoid replacing them with `compare` in the spec.

Keep the original floating-point divisions in ratio keys. Rounding can
create a tie that cross multiplication would miss. Check the tie-breaker
too. The prover uses integer products only when it can prove exactness.

For [exact F# filters](https://onurgumus.github.io/DotNetProve/topics/list-pipelines.html#checking-an-exact-filter),
use `Prove.IsFilterOf(source, result, predicate)` from the matching
`annotations/Prove.fs`. State the expected rule independently with a
pure predicate. Check a missing match, a duplicate and a changed cutoff.
For [filter monotonicity](https://onurgumus.github.io/DotNetProve/topics/list-pipelines.html#raising-a-filter-cutoff),
use `Prove.IsSubsequenceOf(earlier, later)` to allow new matches while
preserving order and duplicates. Include equal cutoffs and test a strict
boundary. Check exact eligibility separately. Use the same input list and
predicates that give equal answers for equal values. Separate lists or
string identity tests need a proven length of at most eight on each side.

For [F# lists of records with decimal totals](https://onurgumus.github.io/DotNetProve/topics/list-pipelines.html#filtering-records-by-a-total),
check overflow before the cutoff and test inclusion at the boundary separately.
A filter returning no rows passes `List.forall`. If the application guarantees
a safe range for each amount, use a named predicate with `List.forall`.
Check the total independently on a single record. For optimized `List.sumBy`
or zero-seeded additive `List.fold`, try nonnegativity and an upper bound
of length times the per-item maximum. These checks can cover every list
length. When prepending a nonnegative item, leave room below `Int32.MaxValue`
and check that the total cannot decrease. Decimal addition can round.
A proven inner length of at most eight also allows exact evaluation.
Use only bounds justified by the application. An inconclusive fold leaves
the claim open.

For [F# list transformations](https://onurgumus.github.io/DotNetProve/topics/list-pipelines.html#comparing-a-list-before-and-after-a-map),
use a read-only `List.map` and compare the original and updated lists with
`List.forall2` in an optimized build. Check preserved fields and the intended
change separately. A nondecreasing total can hide a missing update.
Mapping evaluates every element. A pair predicate can return false before
it reaches a length mismatch. Check a faulty update and any overflow.

For [F# callback purity](https://onurgumus.github.io/DotNetProve/topics/side-effects.html#automatic-purity-inference-for-f-callbacks),
leave ordinary helpers unannotated, including in Release. To inspect a
call that was inlined, try a separate build with `-p:Optimize=false`.
Check a read and a write through the same capture. Use `[<Pure>]` or `--fsharp-purity`
for an independent method guarantee. Check exceptions and overflow
separately. An unresolved callback leaves the collection claim open.

For [higher-order F# folds](https://onurgumus.github.io/DotNetProve/topics/list-pipelines.html#higher-order-folds-in-f),
pass a concrete callback to the real helper. Check both branches when
selecting a closure and test different captured values. Include the empty
seed and an order-sensitive example for `List.foldBack` or `Array.foldBack`.
For arbitrary lengths, keep callbacks read-only and track changing values
in the accumulator. A successful short example alone gives no induction proof.

For [F# list pipelines](https://onurgumus.github.io/DotNetProve/topics/list-pipelines.html#checking-a-list-pipeline),
test the real composition and capture different first arguments. Check an
exact single-element result as well as bounds on the aggregate. A map
visits every retained item. Check the first decisive element for `List.exists`,
`List.forall` and `List.tryFind`, including an empty list, a miss and a
later element that would throw if reached.

For [F# computation expressions](https://onurgumus.github.io/DotNetProve/how-to/check-computation-expressions.html),
use the real builder. Check the result on both success and failure. A
`Contract.Assert` after `let!` applies only when the builder runs that
continuation. A failure in a generated `Invoke` can point to this assertion.
Supply a concrete callback whose compiled body is available.

For [FsToolkit.ErrorHandling](https://onurgumus.github.io/DotNetProve/reference/fsharp.html#fstoolkit-examples),
check a Release build with the package DLL beside the proof assembly.
Exercise `do!` with both `Ok ()` and `Error`, and distinguish `Ok None` from
`Error` in `resultOption`. For `validation` with `and!`, check the order of
accumulated errors. Keep fixed-length traversal checks separate from claims
about arbitrary lists. Treat comparisons that depend on a struct's custom
equality as unresolved, including inside nested `Result` payloads.

For `taskResult`, await the computation directly in a `[<Prove>]` task
returning `bool`. This includes a local F# helper returning `TaskResult.ofResult`.
For `asyncResult`, use `Async.RunSynchronously` in a Boolean spec. A spec
returning `Async<_>` is skipped because it never runs the workflow.
Check `ofResult`, `map` and `bind` on both cases and distinguish
the first error from a later one. These examples use already available
results. Leave nested task suspension, external awaits, explicit cancellation,
timeouts and reference identity unresolved.

## Copying lists to arrays

For length and indexed reads, use `Array.ofList` or `List.toArray` on
indexed lists of integral values, Booleans, characters or supported
reference records. For `groups |> List.map Array.ofList |> Array.ofList`,
use a direct conversion. Check every row against array limits, including
rows the caller ignores. For large or symbolic lists on 32-bit targets,
check the total number of elements and the row count. If the total
is unavailable, allow for the row count times the maximum row size. Writes and array identity are unsupported.
See [copying lists to arrays](https://onurgumus.github.io/DotNetProve/reference/fsharp-lists.html#copying-lists-to-arrays).

## Numeric lists

For [minimum, maximum, average and counts](https://onurgumus.github.io/DotNetProve/reference/arrays-and-spans.html#empty-inputs),
check empty and null inputs separately. Use `NoThrow` on the real guard.
On integer arrays and [F# lists](https://onurgumus.github.io/DotNetProve/reference/fsharp-lists.html#empty-inputs-to-min-max-and-average),
try the optimized build without imposing a length cap. For LINQ on
`List<int>`, establish the exact runtime type to exclude custom enumeration.
Check that `MinBy` and `MaxBy` keep the first tie. Test two keys that
throw different exceptions and verify that only the first is reported.
For `int?[]`, include a nonempty all-null input. `Min()`, `Max()` and
`Average()` then return null, and `Count()` still counts every slot.
An empty count is zero. Safety of an average does not establish its numeric
value on long inputs.

In C# `Contract.ForAll` and `Contract.Exists`, read `Count` and the indexer
directly on a [numeric list](https://onurgumus.github.io/DotNetProve/reference/collections.html#numeric-lists).
Use the current count as the exclusive upper bound and check empty lists.
A write or a getter through an interface can leave the predicate unresolved.

## Queues and stacks

For a stack of text and position pairs, try `Stack<(string, int)>` in C#
or `Stack<string * int>` in F#. Check both fields after successive pops.
Keep the stack local and use explicit pushes and pops. Different stack
contents at a branch join can cause a skip.

For [local integer queues and stacks](https://onurgumus.github.io/DotNetProve/reference/collections.html#queues-and-stacks),
use a separate result spec. A counted array loop can insert once per
iteration and optionally remove one item when `Count > limit`. Keep the
limit fixed and ignore the removed value. A queue keeps the last inputs
and a stack keeps the first. Check the order of two successive removals,
zero and oversized limits, and empty `Try` reads. A queue supplied as an
input has unknown contents and leaves the claim open.

When [a branch chooses a queue](https://onurgumus.github.io/DotNetProve/reference/collections.html#choosing-a-queue),
keep the selection in the implementation. Check the inserted item through
the original reference and the other queue's count. If both names can
refer to the same queue, check that both observe the same change.

For [a partition into two queues](https://onurgumus.github.io/DotNetProve/reference/collections.html#dividing-work-between-two-queues),
start with distinct empty integer queues. Select one with a flag or a
comparison against a literal, then enqueue the input index. Check both
counts, the classification and the order. For a following reduction,
check that the total decreases and the result comes from a nonempty
input class. A safety proof alone leaves the exact winner open.

For [repeating appointments](https://onurgumus.github.io/DotNetProve/reference/collections.html#repeating-appointments),
compare the first two remaining times and check that their difference
is less than the period. Start with a partition of indices, remove one
from each queue and put the earlier time back one input length later.
Try returning it at its old time. Check a leading run separately from
an arbitrary interleaving.

To [compare schedules](https://onurgumus.github.io/DotNetProve/reference/collections.html#comparing-schedules),
write a separate helper that partitions the same input with the same
test. Remove both fronts and give the earlier side a fresh ticket
`n + (n - a.Count - b.Count)`, computed before the removals. Stop as
soon as either queue empties. Compare the final counts or the surviving
side. Try a premature exit as a negative check.

For a one-step comparison on strings, find the first index `cut` with a
different queue label from position zero. Establish that the entire
preceding prefix has the initial label. Compare the original schedule
with `s.Remove(cut, 1).Substring(1) + s.Substring(0, 1)`. Both loops
must preserve order. Try appending the removed label as a negative check.

To [drain a collection into an array](https://onurgumus.github.io/DotNetProve/reference/collections.html#draining-a-collection-into-an-array),
start each drain at zero and store one `Dequeue()` or `Pop()` result
directly at each index. Keep existing helpers when the caller creates
the collection and passes it to them. A supported counter loop or array
map may run between the fill and drain. Check the length and all
positions against the values at insertion time. For a partial drain,
check what remains. Try a short destination with `Count > 0`
and a long one with `i < output.Length`. For a priority queue of
indices, check distinctness as well as order and range. Permit ties.

## Priority queues

For [PriorityQueue](https://onurgumus.github.io/DotNetProve/reference/collections.html#priority-queues),
start with a locally constructed queue using the default comparer and
32-bit or 64-bit integer elements and priorities. Check that the smallest
priority wins, that `Peek` agrees with the next removal if nothing changes,
and that duplicate entries survive individually. Allow any minimum on
ties. A skipped tie-order check leaves the claim unresolved. Test the
empty queue and distinguish `EnqueueDequeue` from `DequeueEnqueue`.

For ties resolved by position, use `(value, index)` in C# or
`struct (value, index)` in F#. The two fields are signed Int32s. Test
an equal first field and different second fields. The fill can start
at a nonnegative index and stop before an exclusive integer bound.

For [repeated minimum selection](https://onurgumus.github.io/DotNetProve/reference/collections.html#repeated-minimum-selection),
compare the returned sum with `Prove.SumOfRemovedMinima(values, count, eligible)`.
Write the predicate in terms of the numbers of remaining entries before
and after a position. Use a read-only predicate and check that a winner
exists every round. Symbolic proofs support two groups at the ends of
the remaining sequence. Check overlap, the last unseen item, exhaustion
of either group and a tie that changes the next available item.

For [a priority queue filled in a loop](https://onurgumus.github.io/DotNetProve/reference/collections.html#filling-a-priority-queue-in-a-loop),
try a separate spec with an empty local queue in the implementation.
Use a zero-based counted scan over an array and one unconditional
`Enqueue` per iteration. Check the empty case separately. For a returned
index, prove that it is in range and its priority is minimal over all
inputs. A subsequent removal should consume exactly one entry. A skipped
loop check leaves the claim open even if a short replay finds no failure.

To [keep the highest scores](https://onurgumus.github.io/DotNetProve/reference/collections.html#keeping-the-highest-scores),
follow each insertion with a single removal when `Count > limit`.
Keep the limit fixed. Check the count
for zero and oversized limits. For a limit of one, prove that the
returned job has a maximum score. For two, also check that the jobs
come from distinct positions, even when scores tie. Try reversing
the insertion and removal order on a descending pair.

For [a running total](https://onurgumus.github.io/DotNetProve/reference/collections.html#summing-the-largest-entries),
enqueue each signed Int32 as both value and priority. Add it to an
Int64 accumulator and subtract the actual dequeue result on eviction.
Compare the result in a separate spec to
`Prove.SumLargest(values, values.Length, limit)`. Ties count separately,
a nonpositive limit gives zero, and an oversized limit keeps every entry.
For a maximum over full prefixes, use `i + 1` for the prefix length and
check both an upper bound and an attained score. Keep the arithmetic
bounds needed for `NoOverflow`.

## Dictionaries and sets

For [C# dictionaries](https://onurgumus.github.io/DotNetProve/reference/collections.html#dictionaries-maps-and-sets),
use `[DefaultComparer]` on inputs only when justified. Check the old value
as well as the count when distinguishing replacement from a rejected
`TryAdd`. Count bounds apply on successful return. A symbolic count
alone does not show that a dictionary of that size can be allocated.
For [loops over numeric dictionaries](https://onurgumus.github.io/DotNetProve/topics/loops.html#dictionary-lookups-in-a-loop),
try the ordinary optimized C# loop first. A forward `int[]` scan that
stores `seen[nums[j]] = j` in an empty `Dictionary<int, int>` can infer
loop facts, including when a lookup returns early on a match. Keep
input assumptions and the required result in the spec. For loops
needing explicit facts, use `ContainsKey`, guarded
indexer reads and `Count` in invariants. Use `Contract.ForAll` over array
positions to relate a key to its stored index. Check that the lookup
cannot reuse the current position when distinct indices are required.
Treat `inferred dictionary state inconclusive` as unresolved. The inferred
count bounds can admit unreachable states. Try a small concrete array to
check a suspected failure.

For [C# HashSet algebra](https://onurgumus.github.io/DotNetProve/reference/collections.html#hashset-algebra),
use `[DefaultComparer]` only when justified. For an input passed as the
source of a set operation or copy, establish the exact runtime type
to exclude custom enumeration. Record membership at an arbitrary key
before mutation. Include shared references, empty inputs and overlap.
Use `SetEquals` for contents and `==` for identity. A subset check alone
allows losing every member. Reproduce a failure with local sets when
the reported counts alone do not identify the keys.

For [F# set algebra](https://onurgumus.github.io/DotNetProve/reference/collections.html#f-set-algebra),
use stable keys. Check `Set.isSubset after before` to rule out new members.
For an exact rule, compare `Set.contains` at an arbitrary key with an
independent condition. Equal counts can hide a replacement. Include
overlap and empty inputs. Algebra supports up to ten input sets per key
type. Replay a concrete failure with sets built from literals when a
reported input count leaves the keys unknown.

For [constant spans](https://onurgumus.github.io/DotNetProve/reference/arrays-and-spans.html#array-literals)
check the last valid index and the first invalid one. A writable alias can
prevent use of the compiler's data. For [integer conversions](https://onurgumus.github.io/DotNetProve/reference/text-and-numbers.html#integer-conversions-and-bits)
check both ends of the destination range and the exception just outside it.
For enum array literals, include the assembly that defines the storage type.
Test native literals in optimized F# list predicates at each target width.

## Text, dates and IDs

For [`Encoding.Unicode`](https://onurgumus.github.io/DotNetProve/reference/text-and-numbers.html#utf-16-little-endian-encoding),
check `GetBytes(s).Length` or `GetByteCount(s)` against twice the non-null
string's length. Bytes are little-endian. Test slices that split a surrogate
pair, since each lone surrogate becomes `FD FF`. Both methods throw
`ArgumentNullException` on a null string.
For decoding, `GetCharCount(bytes)` rounds half the byte count up.
`GetString(bytes)` replaces a trailing byte with U+FFFD. Check that the
result fits in a .NET string, and keep later array writes separate from
the contents read at the call.

For [UTF-8 and Base64Url](https://onurgumus.github.io/DotNetProve/reference/text-and-numbers.html#utf-8-and-base64url),
bound the UTF-16 length before encoding. UTF-8 uses one to three bytes per
unit on average. For `n` bytes the unpadded token has `(4L * n + 2L) / 3L`
characters. Guard `Base64Url.DecodeFromChars` with `Base64Url.IsValid`.
A null string converts to an empty character span. Check that the decoded
byte count fits the span length and the UTF-16 length from
`Encoding.UTF8.GetString` fits the byte count. A complete token from
`EncodeToString` is valid and decodes to the bytes at encoding time.
Check the URL-safe alphabet when choosing a separator. For a UTF-8
round trip, pass the unchanged bytes to `GetString`, directly or through
Base64Url. UTF-8 and URI escape round trips preserve well-formed UTF-16
and replace each lone surrogate with U+FFFD. Keep malformed inputs in
scope when the API allows them. Report any `utf8` capacity assumption.

For [one separator](https://onurgumus.github.io/DotNetProve/reference/text-and-numbers.html#splitting-on-one-character),
use `text.Split('.')` or F# `text.Split '.'` with `StringSplitOptions.None`.
Check the receiver's nullability and include empty parts. Each original
part is non-null, no longer than the source and free of the separator.
For symbolic text, leave unconfirmed counterexamples open. If a precondition
depends on a split, check that the prover established an allowed input.
For a split after `Regex.Replace`, the witness must also reproduce the
replacement. An inconclusive entry check leaves the claim open.

For [invariant casing](https://onurgumus.github.io/DotNetProve/reference/text-and-numbers.html#invariant-casing)
on managed .NET, call `ToUpperInvariant()` or `ToLowerInvariant()` directly.
Check null receivers, unchanged UTF-16 length and equal results for equal
inputs to the same method. Use literal inputs for exact character checks.
Leave unconfirmed counterexamples open.

For [framework text results](https://onurgumus.github.io/DotNetProve/reference/text-and-numbers.html#uri-escaping-regex-replacement-and-json-names),
check URI bounds in UTF-16 units. Unescaping cannot increase that length.
Use literal regex patterns and replacements
and distinguish the built-in camel-case policy from custom policies.
Report `uri` capacity and `regex` assumptions. An inconclusive result leaves
the claim open. Never infer specific regex matches from a non-null return.
Use a short literal input to check a concrete replacement. For case-insensitive
matching, use `RegexOptions.CultureInvariant` only if the program requires it.
Check the escaped length of a reported URI input, including boundary cases.
The prover can confirm a counterexample with a real regex replacement and
an invariant offset parse. For supported `DateTimeOffset.TryParseExact`
formats, literal text and exact replacements give concrete parse results.
Check the reported field values and assumptions.

These calls have [exact rules](https://onurgumus.github.io/DotNetProve/reference/text-and-numbers.html#strings),
so a proof that uses them stays unconditional:

- When a branch chooses a substring or a literal, check the selected length
  and each character. Include a nonzero starting offset. Choose the text
  outside a quantified predicate and quantify over its positions.
- On managed .NET, [`text.Remove(start, count)`](https://onurgumus.github.io/DotNetProve/reference/text-and-numbers.html#removing-a-range)
  removes UTF-16 code units. Check the start against the length, then
  the count against `text.Length - start`. Check both sides of the cut
  and include a zero-length removal at the end.
- On managed .NET, `text.ToCharArray()` copies the current UTF-16 contents
  into a writable array. Check a substring with a nonzero start and verify
  that a write leaves the original text unchanged.
- `new string(chars)` accepts null as empty text. The range constructor
  `new string(chars, start, length)` requires a non-null array. Check
  `0 <= start && start <= chars.Length` and then
  `0 <= length && length <= chars.Length - start` to avoid a wrapping sum.
  Include an empty tail and test later array writes. Check the string
  length limit on large arrays.
- `IsNullOrWhiteSpace`, `char.IsWhiteSpace` and `char.IsDigit`. `IsDigit` accepts
  digits of every script. Write `c >= '0' && c <= '9'` when only ASCII is meant.
- `Trim`, `TrimStart` and `TrimEnd` without an argument or with one `char`.
- `StartsWith` and `EndsWith` with a `char` or with `StringComparison.Ordinal`,
  and `Contains` with a `char` or a literal. Without `Ordinal`, the string
  overloads of `StartsWith` and `EndsWith` depend on the culture and are skipped.
  Ask the user before changing production code to `Ordinal`, because results can
  differ.
- `CompareOrdinal` and F#'s string `compare`, `<` and `>`. Test only the sign.
- `Guid` equality, and `DateTime` and `TimeSpan`
  [arithmetic](https://onurgumus.github.io/DotNetProve/reference/fsharp.html#calculating-with-time-values).
  `makes a date out of range` is a real failure: .NET throws there. Limit the
  date in the spec when the caller guarantees it.

Use `Seq.forall` or `Seq.exists` directly over an inclusive F# integer
range or [runes](https://onurgumus.github.io/DotNetProve/reference/text-and-numbers.html#unicode-categories-and-runes).
Check an empty range and the last index. Distinguish a UTF-16 `char` category
from `Rune.GetUnicodeCategory` on a whole scalar. For XML, check
`XmlConvert.IsXmlChar` and pass the low surrogate first to
`XmlConvert.IsXmlSurrogatePair`. Include paired and unpaired surrogates.

For [local enumerators](https://onurgumus.github.io/DotNetProve/reference/fsharp.html#enumerating-an-integer-range-or-list)
over F# integer ranges or indexed numeric lists, check `MoveNext()`
before each `Current`. Include empty inputs, descending steps, integer
limits and repeated moves after exhaustion. Copies of the reference
share a position. External enumerators and use after disposal are unsupported.

For `DateTime(year, month, day)` or `DateOnly(year, month, day)`, test
invalid days and the Gregorian century rule. Read `Year`, `Month` and `Day`
to limit the domain. For span searches, check both a miss and the absence
of earlier matches. For a linked list or sorted dictionary field write,
look for the conditional normal return and check the scope of the change
before relying on a proof about other fields.

For `DateTimeOffset` arithmetic, check local and UTC bounds. Replay both
the UTC ticks and the offset in minutes. For `Deterministic`, equal instants
can have different offsets. Use `UtcTicks` for an instant. Module-level
constant dates and durations can be used directly. For [invariant parsing](https://onurgumus.github.io/DotNetProve/reference/fsharp.html#checking-rules-after-parsing),
use a literal or local array of literal formats. Use `AssumeUniversal` for
a literal Z suffix and `.FFFFFFF` for optional fractions. Check rules on
the success path. The model allows any valid result there.
Confirm a parsing counterexample on the runtime before changing the rule.

For [F# interpolated messages](https://onurgumus.github.io/DotNetProve/reference/text-and-numbers.html#f-interpolated-validation-messages),
use a supported concrete type at the call to a generic helper. If a hole
is skipped, check the named parameter and consider an explicit type annotation.
Check the validation decision even when an error includes a number. Boolean
text and integer digits are exact. Floating-point and decimal characters are
unknown, and current-culture formatting can give conservative length failures.
Replay failures that depend on those characters before changing the rule.

For [C# numbers as text](https://onurgumus.github.io/DotNetProve/reference/text-and-numbers.html#numbers-as-text),
use `CultureInfo.InvariantCulture` when a negative number must start with `-`.
Report the `culture` assumption on current-culture proofs. Parse only text that
the same check formatted. To state a text format, use
[`Regex.IsMatch`](https://onurgumus.github.io/DotNetProve/reference/text-and-numbers.html#matching-a-pattern)
with a literal pattern and `\z` at the end, since `$` also accepts a final
newline. Report the `regex` assumption.

For [objects in an array](https://onurgumus.github.io/DotNetProve/reference/arrays-and-spans.html#writing-to-an-object-in-an-array),
ask whether one object can fill two slots. If not, require
`!ReferenceEquals(items[0], items[1])`. Otherwise keep the sharing
counterexample and fix the code.

A `StateMachine` skips `IsNullOrWhiteSpace` on a command's text. Put the test in an
opaque helper with `NoInlining` when the rule doesn't depend on what is blank, and
report the condition.

[Deterministic](https://onurgumus.github.io/DotNetProve/topics/side-effects.html#clock-readings-and-generated-values)
models each `DateTime.UtcNow` or `Guid.NewGuid()` read independently. For other
checks, pass the time or ID as an argument so the proof covers every value.

For [injected clocks](https://onurgumus.github.io/DotNetProve/topics/side-effects.html#injected-clocks),
report the `timeProvider` assumption when a call to `GetUtcNow()` has an
unknown implementation. Reads can differ and null still needs a guard.

## F# song selection

Keep [time values](https://onurgumus.github.io/DotNetProve/reference/fsharp.html#comparing-time-values)
in records and options for comparisons. Compare `DateTimeOffset` by UTC
instant, `DateTime` by ticks and `TimeSpan` by signed duration. Check equality
at the last airtime. For [F# maps](https://onurgumus.github.io/DotNetProve/reference/collections.html#f-map-and-set)
with string or integer entries, use equality against `Map.add k v before`
in a helper called from `Ensures` to guarantee all other keys survive. Use a read-only `Map.forall` predicate
for individual bindings. A predicate that allows just one key implies
`Count <= 1` because every entry needs a distinct key.
For point lookups and updates, keep single-case reference union IDs
over strings or integers with generated comparison. The ID can carry a
phantom type parameter. Values can be those IDs or immutable F# reference
records with scalar, string or wrapped ID fields, including generic records
with concrete type arguments. After matching `Map.tryFind`, distinguish a
missing key from `Some null`. Check nullable fields at the instantiated
type, such as `Note` in `Noted<string | null>` when `Note: 't`.
Use a concrete type such as `Queue<int>` for record copies. If the prover
reports erased nullability on a generic field store, the check remains
unresolved. Inspect the input signature and the value passed to the
constructor. Guard `Map.minKeyValue` and `Map.maxKeyValue` with a nonempty
check on integer-keyed maps. Use the returned pair for the next lookup.
Map equality can allocate. The prover skips equality for floating-point
values, even when comparing a map to itself. Guard indexer reads. Map
witnesses show observed input entries and can omit other keys. Use partial active patterns directly,
including Boolean and parameterised forms. On a skip, follow the field path
and check the operations in each pattern.
