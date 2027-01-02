# Lists, priority queues, dictionaries, maps and sets

Use this page to look up which collection operations the prover can check, and what
it assumes about them. For step-by-step guides, start with
[Keep the original applications when using HashSet](../how-to/check-hashset.md) or
[Select the right beneficiary IDs with F# sets](../how-to/check-beneficiaries.md).

| Collection | Section |
| --- | --- |
| `List<int>` and other numeric lists, F# `ResizeArray` | [Numeric lists](#numeric-lists) |
| `ResizeArray<Record>` | [F# record builders](#f-record-builders) |
| `List<string>` | [Lists of strings](#lists-of-strings) |
| `List<Car>`, where `Car` is a sealed class | [Lists of objects](#lists-of-objects) |
| `IList<T>`, `ICollection<T>`, `ISet<T>`, `IDictionary<TKey, TValue>`, `IEnumerable<T>` and the read-only interfaces | [Collection interfaces](#collection-interfaces) |
| `ImmutableList`, `ImmutableArray`, `ImmutableDictionary`, `ImmutableHashSet` | [Immutable collections](#immutable-collections) |
| `Queue<T>` and `Stack<T>` | [Queues and stacks](#queues-and-stacks) |
| `PriorityQueue<TElement, TPriority>` | [Priority queues](#priority-queues) |
| `Dictionary`, `HashSet`, F# `Map` and `Set` | [Dictionaries, maps and sets](#dictionaries-maps-and-sets) |
| Union, intersection, subset | [HashSet algebra](#hashset-algebra), [F# set algebra](#f-set-algebra) |
| Immutable F# lists | [F# lists](fsharp-lists.md) |
| `Queue`, `Stack` and the Zero collections | [Queue and stack ownership](#queue-and-stack-ownership), [Zero collection ownership](#zero-collection-ownership) |

These words appear throughout:

- **Skipped**: the code uses something the prover doesn't support, so your question
  stays open.
- **Alias**: a second reference to the same object. A change made through one
  reference is seen through the other.
- **Ownership check**: a separate, experimental check of who may use or change an
  object, and until when. See [check ownership](../how-to/check-ownership.md).

## Lists

### Numeric lists

For `List<T>` (F# `ResizeArray`) with numeric elements up to 64 bits, the prover
supports:

- Empty and capacity constructors, and collection initializers
- `Count` and indexing
- `Add`, `Insert`, `Remove`, `RemoveAt` and `Clear`
- `ToArray`
- `foreach`, as shown in [looping over a collection](../topics/loops.md#looping-over-a-collection)

A list of small structs, such as `ResizeArray<Region>`, supports the same
operations except `ToArray`, read-only views and searches like `Contains`. Every
number in the struct must have the same size, for example all `int64`, because
padding would change how many elements fit in memory.

For a fresh list of structs, the prover can keep conditional writes separate
until the caller reads the elements. For example,
[coverPoint](../../tests/fsharp/ListPartitions.fs) checks whether an arbitrary
point belongs to exactly one output interval when it belongs to the input.
The helper may emit zero, one or two intervals.

This optimization tracks up to 32 memory versions of one list. A write whose
count is unknown uses the ordinary memory model. The limit does not restrict
the inputs or list length. When arithmetic contains products, the prover
can split the goal on comparisons with constants seen before allocation.
It must prove the goal both when all the comparisons hold and when at least
one fails. The example `otherFactor` returns false in the second case.

Two references can point to the same list. A write through either one changes what
both observe. It must also respect `Prove.Modifies`, which declares
[which memory a method may write](../topics/arrays.md#array-frame-conditions).

A [quantified predicate](../../tests/csharp/PredicateReads.cs) can read
`Count` and `values[i]` directly on a numeric `List<T>`. For example,
`Contract.Exists(0, values.Count, i => values[i] == x)` asks whether
the list contains `x`. The prover checks each index against the current
count. Writes inside the predicate and calls through an interface that
could dispatch to user code can leave the check unresolved.

#### Read-only views

The prover follows `Count` and indexed reads through these views:

- Local or returned `IReadOnlyCollection<T>`, `IReadOnlyList<T>`, `ICollection<T>`
  and `IList<T>` views of a whole array or an exact list of supported scalar
  values, including `char` and `bool`. An interface that is a parameter follows
  [other rules](#collection-interfaces).
- The `ReadOnlyCollection<T>` returned by `List<T>.AsReadOnly()`.
- A fresh `IList<T>[]` returned as `IList<IList<T>>` for primitive numeric
  elements such as `int`. Use a constant outer index to select a row. A
  row can be a whole array or an exact list. A helper can take a known
  row as an `IList<T>` parameter and read it at a symbolic inner index.
  [Find the Difference of Two Arrays](../leetcode/find-the-difference-of-two-arrays.md)
  uses `Contract.Exists` and `Contract.ForAll` to read both rows this way.
  The prover checks the receiver of each interface getter. Writes in
  these predicates remain unsupported. In assemblies with object
  invariants, the separate check for callbacks that might write through
  a capture can still reject an interface call. See the
  [array view tests](../../tests/array-limits/FlagScans.cs).
  A symbolic outer index or a memory update
  that leaves the row identity unknown can cause a skip.

"Exact" means that the object is a `List<T>` itself and not a subclass. Construct the
list locally, or establish its type as shown under
[aggregation and search](#aggregation-and-search).

Reads use the current contents and bounds. For an array, an invalid index through
`IReadOnlyList<T>` or `IList<T>` throws `ArgumentOutOfRangeException`, while direct
array indexing throws `IndexOutOfRangeException`. See the
[view examples](../../tests/immutability/Frames.cs) and the
[returned Boolean array](../leetcode/kids-with-the-greatest-number-of-candies.md).

#### Capacity and growth

- Capacity and count must fit in `Array.MaxLength`. Before `Add` or `Insert` on an
  input list, use a guard or a precondition that leaves room for another element.
- On 32-bit .NET an input list may be full. The prover checks whether its current
  buffer and the new, larger buffer can exist at the same time while it grows. For a
  full nonempty list, .NET doubles the capacity up to `Array.MaxLength`. For example,
  a list of 402,653,184 integers can need 1.5 GiB plus 3 GiB while copying.
- The model does not track spare capacity, so it can warn when a particular list
  already has room. For lists created locally, it checks only the minimum size.

#### Aggregation and search

- [Seeded LINQ `Aggregate`](../topics/list-pipelines.md) supports integral or enum
  elements and a folder that only reads. The folder is the function that combines the
  running result with the next element.
- On `List<int>`, [minimum, maximum, average and counts](arrays-and-spans.md#empty-inputs)
  use the current elements and count. Guard `Min`, `Max`, `MinBy`, `MaxBy` and
  `Average` with `values.Count > 0` when an empty list needs special handling.
- For these LINQ operations, `Aggregate`, `All` and `Any`, a subclass of `List<T>` could change what is
  enumerated. Use a list constructed locally, or establish the exact type of a
  non-null list with a runtime check such as `xs.GetType() == typeof(List<int>)`.
  Calls on list parameters without that check are skipped.
- `Contains` and `IndexOf` support integral elements. The search is exact for a known
  count of at most 64. For a longer list the result is the first match, or -1 when no
  element matches.

#### Sharing and invariants

An input list may share its backing array, the array in which it stores its elements.
A shallow copy can share it, and so can an array that a custom collection kept when
the list was constructed from it. The prover therefore skips:

- Element accesses, when other list or array inputs or fields of the same element
  width could share that storage.
- Writes, when a span input could view list storage, even through a union.
- List reads in object invariants, because an alias can change the list.

It also skips `Capacity`, `Sort`, `CollectionsMarshal` and classes derived from `List<T>`.

To check for a span that is out of date after a list edit, use the experimental
[list ownership check](../how-to/borrow-lists.md). It tracks
`CollectionsMarshal.AsSpan` on primitive lists. The checks of values described above
still skip that operation.

### F# record builders

A fresh `ResizeArray<Part>` can hold a sealed F# reference record with
getter-only fields containing numbers or plain numeric structs. The
record can mix widths. Construct the builder with no arguments or an
initial capacity. Use `Count`, indexed reads and writes, `Add`, `Insert`,
`RemoveAt` and `Clear`.

`List.ofSeq` and `Seq.toList` save the current sequence of references.
Editing the builder later leaves the saved order and length intact.
Repeated entries can still point to the same object.

For example, [snapshot](../../tests/fsharp/RecordBuilders.fs) saves two
records, replaces the first element and clears the builder. It checks
that the saved list still has both original references in order using
`System.Object.ReferenceEquals`.

This model requires a locally constructed builder. It skips incoming
builders, records with writable properties or type invariants, and
equality searches such as `Contains`. It gives no ownership guarantee.

### Writes to other collections

A method can update a running total and append a line to a
`LinkedList<string>` field. A proof about the total is conditional on the
append returning normally and changing only the collection. The report
names this assumption. Use `--require-unconditional` to reject it.

This covers `AddFirst` and `AddLast` when the node is discarded, and
`SortedDictionary.Add` and indexer writes to a readonly field initialized
with the default constructor. Use strings or built-in integers. A custom
comparer, mutable items and queries about the contents remain unsupported.

### Lists of strings

For a `List<string>` constructed locally, the prover supports empty and capacity
constructors, `Count`, indexing, `Add`, `Clear` and `ToArray`. An alias sees changes to
the list. An array from `ToArray` has its own storage, so later changes to the list
don't affect it.

You can use `Count` in a loop invariant, for both numeric and string lists.

A `List<string>` parameter supports `Count`, indexing and `Add`. Items may
be null. Two parameters can refer to the same list, so adding to one can
change the count of the other. For other reference elements such as
`List<Uri>`, you can read `Count` even when item access is unsupported.
String list fields remain unsupported.

### Lists of objects

A `List<Car>` holds references, where `Car` is a sealed class. Two items, or an item and
another parameter, can be the same car. This check fails when `a` and `b` are the same car:

```csharp
public sealed class Car
{
    public bool IsRunning { get; private set; }

    public void Start()
    {
        Contract.Requires(!IsRunning);
        Contract.Ensures(IsRunning);
        IsRunning = true;
    }
}

static void StartBoth(Car a, Car b)
{
    Contract.Requires(!a.IsRunning && !b.IsRunning);
    var cars = new List<Car>();
    cars.Add(a);
    cars.Add(b);
    cars[0].Start();
    cars[1].Start();
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

[<Sealed>]
type Car() =
    let mutable running = false
    member _.IsRunning = running
    member this.Start() =
        Contract.Requires(not this.IsRunning)
        Contract.Ensures(this.IsRunning)
        running <- true

let startBoth (a: Car) (b: Car) =
    Contract.Requires(not a.IsRunning && not b.IsRunning)
    let cars = ResizeArray<Car>()
    cars.Add a
    cars.Add b
    cars[0].Start()
    cars[1].Start()
```

Add `!ReferenceEquals(a, b)` to the `Requires`, and it proves.

Lists of objects support the operations of numeric lists except `ToArray`. `Contains`,
`IndexOf` and `Remove` compare references, so they are skipped for a class with its own
`Equals`, which includes every record. A list in a field can contain null even when its type
says otherwise. See the
[list examples](../../tests/collection-interfaces/CarLists.cs).

Checks are skipped when the element class isn't sealed, or when it has a field that is a
`string`, a nullable value such as `int?`, or another object. Numbers, `bool`, enums,
`decimal`, `DateTime` and `Guid` are fine. To check the rules of such a class today, keep the
state that they use in a sealed class with only those fields.

### Collection interfaces

A parameter can be an interface:

| Interface | Supported members |
| --- | --- |
| `IEnumerable<T>` | `foreach`, `Contract.ForAll` and `Contract.Exists` |
| `IReadOnlyCollection<T>`, `IReadOnlyList<T>` | The above, `Count` and indexing |
| `ICollection<T>` | The above without indexing, `Add`, `Remove`, `Clear`, `Contains` and `IsReadOnly` |
| `IList<T>` | The above, indexing, `Insert`, `RemoveAt` and `IndexOf` |
| `ISet<T>`, `IReadOnlySet<T>` | `Contains`, `Count` and `foreach`. For `ISet<T>` also `Add`, `Remove`, `Clear` and `IsReadOnly` |
| `IDictionary<TKey, TValue>`, `IReadOnlyDictionary<TKey, TValue>` | `ContainsKey`, `TryGetValue`, indexing, `Count` and `Keys`. For `IDictionary` also `Add`, `Remove`, `Clear` and `IsReadOnly` |

Elements, keys and values can be integers, strings or sealed classes, with the
[exceptions below](#limits-of-collection-interfaces).

#### What is assumed about a collection

Any class can implement `IList<T>`, and could return a different item on every call. A proof
about an interface parameter therefore assumes **standard collection behavior**: the object
keeps its elements like the .NET collection of that kind. The verdict is `conditional` and
names the assumption. `--require-unconditional` rejects it.

| Kind | What the proof relies on |
| --- | --- |
| `IList<T>` | Items stay in order, and `Add` puts the new one last. |
| `ICollection<T>` | The order is unknown. `Add` can ignore an item that the collection already holds, as a set does. |
| `ISet<T>` | No item appears twice. The order is unknown, and can change after `Add`. |
| `IDictionary<TKey, TValue>` | No key appears twice. Two keys can have the same value. Strings compare by their characters and objects by reference. |

A class with its own `Equals` can make a set ignore an item that is a different object. The
prover allows for that, so less can be proved about such a set. A set or a dictionary that was
given its own comparer can do the same, and the assumption excludes it.

When a method changes one collection and reads another, the proof can also assume **separate
collections**: no parameter is a live view of another one. For example, the
`ReadOnlyCollection<T>` from `items.AsReadOnly()` changes along with `items`. Two parameters
that are the same object are not excluded. The prover checks that case.

#### Collections that can't change

An array is an `IList<int>`, and its `Add` throws. Writing through an interface parameter is
reported as `changes a collection that may be read-only` until you rule that out:

```csharp
static void AddLast(IList<int> items, int item)
{
    Contract.Requires(!items.IsReadOnly && items.Count < 100);
    Contract.Ensures(items.Count == Contract.OldValue(items.Count) + 1);
    Contract.Ensures(items[items.Count - 1] == item);
    items.Add(item);
}
```

<div class="fs-alt"></div>

```fsharp
open System.Collections.Generic
open System.Diagnostics.Contracts

let addLast (items: IList<int>) (item: int) =
    Contract.Requires(not items.IsReadOnly && items.Count < 100)
    Contract.Ensures(items.Count = Contract.OldValue(items.Count) + 1)
    Contract.Ensures(items[items.Count - 1] = item)
    items.Add item
```

The bound on `Count` leaves [room to grow](#capacity-and-growth). With `ICollection<int>`
instead of `IList<int>`, the first `Ensures` fails, because a set that already holds `item`
stays the same. Require `!items.Contains(item)` if the count must go up.

#### Dictionary keys

Go through `Keys` to check every entry. Each key comes once:

```csharp
static void StartParkedValues(IDictionary<int, Car> cars)
{
    foreach (int key in cars.Keys)
        if (!cars[key].IsRunning) cars[key].Start();
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/collection-interfaces-fsharp/Specs.fs"
let startParkedValues (cars: IDictionary<int, Car>) =
    for key in cars.Keys do
        if not cars[key].IsRunning then cars[key].Start()
```

Without the `if`, this fails even when every car is parked at the start, because two keys can
lead to the same car. `Contract.ForAll(map.Keys, k => map[k] > 0)` states a rule for all
values. `Add` with a key that is already present is reported as
`adds a duplicate dictionary key`.

#### Limits of collection interfaces

- A class used as an element or a value can have only the fields described in
  [lists of objects](#lists-of-objects). One `string` field is enough to skip the check.
- An `IEnumerable<T>` can be a LINQ query that runs again each time it is read. The assumption
  excludes that, so call `ToList` before passing a query to a method that reads it twice.
- `Values`, key and value pairs, `CopyTo`, and set operations such as `UnionWith` are
  unsupported through an interface. So is `Keys` on a `Dictionary<TKey, TValue>` used
  through its own type.
- `Contains` on an `IList<string>` or `ICollection<string>` is unsupported. Use `ISet<string>`.
- Reading `Keys` that were saved before a change to the dictionary is skipped, and so is
  changing the dictionary while going through its keys.
- The contents of a dictionary with string values are unknown after a call to a method that
  has a contract.
- A random selection of operations is compared with the real collections in
  [this check](../../tests/collection-models/check.py). More examples are in the
  [C#](../../tests/collection-interfaces/Interfaces.cs) and
  [F#](../../tests/collection-interfaces-fsharp/Specs.fs) tests.

### Immutable collections

These types from `System.Collections.Immutable` are supported as parameters, results and locals.
Lists and arrays can also be fields.

| Type | Supported members |
| --- | --- |
| `ImmutableList<T>`, `ImmutableArray<T>` | `Count` or `Length`, `IsEmpty`, indexing, `Add`, `AddRange`, `Insert`, `SetItem`, `Remove`, `RemoveAt`, `RemoveRange`, `Clear`, `Contains`, `IndexOf`, and `GetRange` for lists |
| `ImmutableDictionary<TKey, TValue>` | `Count`, `IsEmpty`, indexing, `ContainsKey`, `TryGetValue`, `GetValueOrDefault`, `Add`, `SetItem`, `Remove` and `Clear` |
| `ImmutableHashSet<T>` | `Count`, `IsEmpty`, `Contains`, `Add`, `Remove`, `Clear`, `Union`, `Intersect`, `Except`, `SymmetricExcept` and the comparisons such as `SetEquals` and `IsSubsetOf` |

You can create them with `Create`, `CreateRange`, `Empty`, `ToImmutableList`, `ToImmutableArray` or a
C# collection expression such as `[.. items, item]`. Items can be numbers, strings or sealed classes,
with the [limits for lists of objects](#lists-of-objects).

Every change returns a new collection and leaves the old one as it was. Forgetting to keep the
result is an easy mistake, and a contract catches it:

```csharp
using System.Collections.Immutable;

public sealed record Order(ImmutableList<int> Prices, int Total)
{
    public Order Add(int price)
    {
        Contract.Requires(Prices.Count < 100);
        Contract.Ensures(Contract.Result<Order>().Prices.Count == Prices.Count + 1);
        Contract.Ensures(Contract.Result<Order>().Prices[Prices.Count] == price);
        return this with { Prices = Prices.Add(price), Total = Total + price };
    }
}
```

<div class="fs-alt"></div>

```fsharp
open System.Collections.Immutable
open System.Diagnostics.Contracts

type Order = { Prices: ImmutableList<int>; Total: int }

let add (order: Order) (price: int) =
    Contract.Requires(order.Prices.Count < 100)
    Contract.Ensures(Contract.Result<Order>().Prices.Count = order.Prices.Count + 1)
    Contract.Ensures(Contract.Result<Order>().Prices[order.Prices.Count] = price)
    { order with Prices = order.Prices.Add price; Total = order.Total + price }
```

Write `Prices.Add(price);` on its own line and return `this with { Total = Total + price }`, and the
first `Ensures` fails.

These classes are sealed, so nothing is assumed about them. A proof is `proved` where the same
method over an `IList<T>` is [conditional](#what-is-assumed-about-a-collection). Two things still
need a contract:

- **A default array.** `default(ImmutableArray<T>)` holds no array, and reading its `Length` throws.
  Require `!items.IsDefault`. This applies to a field too, since no annotation rules it out.
- **The comparer.** Put `[DefaultComparer]` on a dictionary or set parameter when callers never pass
  one with its own comparer. Without it the check is skipped.

A `foreach` over a list or an array of any length works as described in
[looping over a collection](../topics/loops.md#looping-over-a-collection).

#### Limits of immutable collections

- A dictionary or set in a field can't be read. Methods that don't read it can still be checked.
- A `foreach` over a dictionary or a set is skipped, and so are `Keys` and `Values`.
- Builders, `Sort`, and members that take a comparer or a lambda, such as `Find` and `RemoveAll`, are
  unsupported. So are `ImmutableQueue`, `ImmutableStack`, the sorted types and interfaces such as
  `IImmutableList<T>`.
- An immutable collection of collections or of `decimal` is skipped.
- From LINQ, only `All`, `ToArray` and `Any` without a lambda are supported.
- A counterexample shows the length of a list in a field, without its items.
- Random programs are compared with the real collections in
  [this check](../../tests/immutable-models/check.py). More examples are in the
  [C#](../../tests/immutable-collections/Lists.cs) and
  [F#](../../tests/immutable-collections-fsharp/Specs.fs) tests.

### Folds with a record

A seeded fold goes through an array or list and builds up a result from a starting
value. That result can be a
[record accumulator](../topics/totals.md#record-accumulators), such as a balance with
two counters.

- The prover checks the bounds of its fields. It also checks whether two counters of
  the same width that start at zero add up to the number of items processed.
- The result can also be a CLR enum, or contain one. For
  [order state machines](../topics/state-machines.md), the prover can relate an enum
  state to a Boolean field that records whether an event has happened.
- Enum values without a name remain possible unless the proof rules them out.

### Queue and stack ownership

Use the experimental [queue and stack check](../how-to/own-queue-items.md) to follow
who owns an item. It covers moves, peeks, removal, direct tests of `TryPop` and
`TryDequeue`, iteration and primitive snapshots.

The checker recognizes empty and capacity constructors. If you fill the collection
from an arbitrary enumerable, the same reference may occur in it twice.

For functional stacks and two-list queues, see
[borrowing from F# collections](../how-to/borrow-fsharp-collections.md).

### Zero collection ownership

You can skip this section unless you use ZeroCSharp, an SDK for programs without the .NET
runtime or a garbage collector. There, objects can live in an arena, a block of memory that
is freed all at once. An object scope is a `using` block whose objects are freed when it
ends. See [Check arena lifetimes](../topics/arena-lifetimes.md).

Supply the matching executable Zero libraries with
`--corelib System.Private.CoreLib.dll` and `--ref BflatLib.dll`. The ownership check
recognizes the primitive array `AsSpan` overloads, and `CollectionsMarshal.AsSpan` on
primitive lists.

**Growing collections inside a scope**

- The check assumes that Zero collections with a saved `CollectionHome` use that home
  for their backing storage. Under this assumption, growing an outer `List<T>` inside an
  object scope is safe.
- A reference allocated in the scope can enter a local queue only when the queue is
  known to have the same lifetime. Removing the reference preserves its scope.

**`ArenaList<T>`**

- Copies of a primitive `ArenaList<T>` share one header, the small record that points to
  its buffer. Mark a by-value input `[BorrowedMut]` or `[Owned]` for writable access. A
  `[Borrowed]` input can supply a view that is converted immediately to
  `ReadOnlySpan<T>`.
- The checker tracks `Create`, direct `AsSpan`, `Count`, `Capacity`, `IsCreated`, `Get`,
  `Set`, `Add`, `RemoveAt` and `Clear`. Use simple argument loads for these instance
  calls.
- It ends a view as soon as any copy might have changed the list, which is conservative.
- `ArenaList<T>.Add` can replace the buffer in the shared header. Closing an object scope
  on the same arena can free the replacement. Inside a scope, the checker therefore
  accepts `Add` only when every path creates the list in that scope.
- It can flag a safe append when the capacity is sufficient, when the arenas are distinct
  or when the origin of the list is unknown inside a helper.
- Operations that keep the buffer, such as `Set`, can still use an outer handle.

The check assumes that the backing arena is still alive. Raw pointers, arena resets and
arbitrary unmanaged element types remain outside this model.

To check both widths against real Zero assemblies, run this with the .NET 11 SDK:
`python3 tests/zero-ownership/check.py path/to/DotNetProve.dll path/to/zero-libraries`.

## Queues and stacks

Suppose a display keeps the last two readings. After `[4, 7, 3]` arrive,
the oldest visible reading should be `7`. Enqueue each reading and remove
the oldest whenever the queue exceeds the display limit.

```csharp
static int Oldest(int[] values, int limit)
{
    var pending = new Queue<int>();
    for (int i = 0; i < values.Length; i++)
    {
        pending.Enqueue(values[i]);
        if (pending.Count > limit) pending.Dequeue();
    }
    return pending.TryPeek(out int first) ? first : -1;
}

[Prove, NoThrow, NoOverflow]
static bool OldestRetained(int[] values, int limit)
{
    int first = Oldest(values, limit);
    if (values.Length == 0 || limit <= 0) return first == -1;
    return first == values[limit >= values.Length ? 0 : values.Length - limit];
}
```

The spec works for any integer limit. When the limit is zero or
negative, every insertion is immediately removed. Try changing
`pending.Count > limit` to `pending.Count >= limit`. With a limit of
one and input `[4]`, the queue loses the reading and returns `-1`.

The verifier checks the same loop steps for three collections. It
starts with an empty local collection, checks each insertion and
optional removal, and proves which entries remain after each step.

| Collection | Removed when over the limit | After inserting `4, 7, 3` with limit two, in removal order |
| --- | --- | --- |
| `Queue<int>` | Oldest | `7, 3` |
| `Stack<int>` | Newest | `7, 4` |
| [`PriorityQueue<int, int>`](#keeping-the-highest-scores) with each reading as its priority | Smallest | `4, 7` |

Use a zero-based loop over an array with one `Enqueue` or `Push` per
iteration. The element can be the index, an integer that stays fixed
or an array element at that index. The optional removal tests
`Count > limit` and ignores the result of `Dequeue` or `Pop`. The limit
stays fixed. Later reads see the values at insertion time, even if
the array has changed.

Local queues and stacks support `int`, `uint`, `long` and `ulong`.
Use the default constructor or an integer capacity. The model checks
`Count`, `Clear`, `Peek`, insertion, removal and the corresponding
`Try` reads, including the default output on an empty collection.
It follows aliases. An incoming collection with unknown contents or
construction from an enumerable falls outside this inference. The
model omits storage growth
and resource exhaustion. See the [C#](../../tests/csharp/QueueStackLoops.cs)
and [F#](../../tests/fsharp/QueueStackLoops.fs) tests.

Local stacks also support C# `Stack<(string, int)>` and F#
`Stack<string * int>` with `Push`, `Pop`, `Peek`, `Clear` and `Count`.
The two fields travel together, so popping a saved position also restores
its associated text. The prover follows explicit pushes and pops. It
skips joins of incompatible stack contents, `Try` operations on pairs
and general induction over an unknown stack of pairs. See the
[C#](../../tests/csharp/RepeatedText.cs) and [F#](../../tests/fsharp/RepeatedText.fs)
tests.

### Choosing a queue

A dispatcher can select the queue before calling `Enqueue`. The
verifier follows the selected reference, including when a helper
returns it. Check both queues through their original names.

```csharp
[Prove, NoThrow]
static bool RouteOrder(bool rush, int id)
{
    var express = new Queue<int>();
    var regular = new Queue<int>();
    (rush ? express : regular).Enqueue(id);
    return rush ? regular.Count == 0 && express.Dequeue() == id
                : express.Count == 0 && regular.Dequeue() == id;
}
```

The [F# check](../../tests/fsharp/QueueStackLoops.fs) uses
`(if rush then express else regular).Enqueue(id)`. If both names refer
to the same queue, both observe the insertion. The
[C# batch check](../../tests/csharp/QueueStackLoops.cs) covers both
shared and distinct queues.

### Dividing work between two queues

A dispatcher can scan an input once and store each index in the queue
for its class. The first rush order must come before the second, even
if many regular orders separate them.

```csharp
[Prove, NoThrow, NoOverflow]
static bool DispatchIndices(string codes)
{
    var rush = new Queue<int>();
    var regular = new Queue<int>();
    for (int i = 0; i < codes.Length; i++)
        (codes[i] == 'X' ? rush : regular).Enqueue(i);
    if (rush.Count + regular.Count != codes.Length) return false;
    if (codes.Length == 0) return true;
    if ((codes[0] == 'X' ? rush : regular).Peek() != 0) return false;
    if (rush.Count == 0) return true;
    int first = rush.Dequeue();
    return codes[first] == 'X' && (rush.Count == 0 || rush.Peek() > first);
}
```

Use two distinct, initially empty `Queue<int>` instances. Start at zero,
select the receiver with a flag or a comparison against an integer or
character literal, and enqueue the index once. Supported sources include
strings and arrays of `int`, `char` or `bool`. The verifier relates each
processed index to its queue position and checks that the compiled step
extends the right queue. The two counts add up to the number processed.
Swapping the receivers fails on `"X"`. The [F# tests](../../tests/fsharp/QueueStackLoops.fs)
cover both a string range and a while loop over flags.

A subsequent loop can take work from both queues. For example, consume
two entries and put one result back. DotNetProve checks that the total
count strictly decreases, each count stays within its initial size and
an initially nonempty pair keeps at least one entry. Returning both items
fails the decrease check. This leaves termination unresolved.

For `NoOverflow`, the verifier also tries a bound on each live value.
With *m* pending items it checks that *m* is below 65,536 and every
value is nonnegative and below 2³¹ − 32,768 × *m*. Each item removed
from the total frees another 32,768 units of headroom. These are proof
obligations on the initial state and the updates. If they fail, the
candidate cannot establish safety.

### Repeating appointments

Suppose two queues hold appointments in time order. Compare their
fronts, retire the later appointment and repeat the earlier one after a
full period. For `AAB`, the initial times are `A = [0, 1]` and `B = [2]`.
The next A queue is `[1, 3]`. Reusing time zero would give `[1, 0]` and
break the ordering.

The [scheduler tests](../../tests/csharp/QueueStackLoops.cs) start with a
partition of input indices. The input length is the period. When the
loop reads the length, removes two items and inserts one, the verifier
tries to preserve the order. It checks the actual removals and that a
new time comes after both old tails, at most one period after the earlier
front. The remaining times stay strictly increasing in each queue and
span less than a period. If this fails, the verifier can retry the spec
using counts alone.

There is also a useful consequence for a leading run. If B has *m*
appointments and the first *m* slots all belong to A, then all *m*
precede the first B. The verifier checks that A keeps its count while
that lead applies. Taking one item from each side leaves *m* − 1 A
appointments ahead of every remaining B. See the
[opening bloc proof](../leetcode/dota2-senate.md) for a
result that depends on this fact.

### Comparing schedules

Two schedules can make the same decisions with different clocks. In
[`SamePendingCount`](../../tests/csharp/QueueStackLoops.cs), one clock
adds the input length to the earlier time. The other issues consecutive
tickets starting at the input length. Each step reduces the total count
by one, so the number of tickets already issued is
`length - (a.Count + b.Count)`.

For input `ABBA`, both schedules start with A at 0 and 3 and B at 1
and 2. A acts first, removing B at 1 and returning at 4. Then B at 2
removes A at 3. B returns at 6 on the periodic clock and at 5 on the
ticket clock. In both cases A at 4 acts next.

The verifier compares the order of queue labels. For two clocks, both scans
classify the same input snapshot with the same test. Each loop must remove one
front from each queue, put the earlier label after both old tails and
stop with at least one queue empty. This preserves the same sequence of
labels after each step, so the final counts agree. Timestamps can differ.
Changing the input between scans or stopping one loop early can break
the equality. See `ChangedInput` and `PrematureExit` in the same tests.

You can also compare a schedule with its state **after one step**.
In `AfterFirstPair`, the two queues hold positions of A and all other
characters. For `AABy`, the first pair is at 0 and 2. Remove B and
move the first A to the end. The remaining schedule is `AyA`.

```csharp no-check reason="Excerpt from tests/csharp/QueueStackLoops.cs"
string next = lanes.Remove(cut, 1).Substring(1) + lanes.Substring(0, 1);
return PendingA(lanes) == PendingA(next);
```

The removal supplies a candidate position. The verifier checks that it
has the opposite label to the first character and that every position
before it has the first label. It compares the label at an arbitrary
position of the shorter schedule with the corresponding original label,
including the last position where the first job returns. Once these
checks pass, the remaining labels occur in exactly the order produced by
the first queue step. The final counts agree even if the clock changed.
Removing a later job can change the count. In `ABAB`, removing the last
B instead of the first leaves `BAA` and a single A survives instead of two.

### Draining a collection into an array

A stack reverses its input when you pop every item into a new array.
For example, pushing `[4, 7, 3]` and then popping three times gives
`[3, 7, 4]`. This spec checks the length and every position, including
the case where both arrays are empty.

```csharp
static void Fill(Stack<int> items, int[] input)
{
    for (int i = 0; i < input.Length; i++)
        items.Push(input[i]);
}

static int[] Drain(Stack<int> items)
{
    var output = new int[items.Count];
    for (int i = 0; i < output.Length; i++)
        output[i] = items.Pop();
    return output;
}

static int[] Reverse(int[] input)
{
    var items = new Stack<int>();
    Fill(items, input);
    return Drain(items);
}

[Prove, NoThrow, NoOverflow]
static bool ReverseOrder(int[] input)
{
    var output = Reverse(input);
    return output.Length == input.Length &&
        Contract.ForAll(0, output.Length, i => output[i] == input[input.Length - 1 - i]);
}
```

Try replacing `Stack`, `Push` and `Pop` with `Queue`, `Enqueue` and
`Dequeue`. On input `[1, 2]`, the first output is now `1`. The spec
requires `2`.

The verifier follows the stack from its creation in `Reverse` through
both helpers. The loops can also live in one method. A separate counter
loop or array map can run between them. For example, clearing the input
array after `Fill` leaves the saved values intact. The spec above would
then need to compare the output with the original values.

Start each drain at index zero, write one removal directly to
`output[i]` and increment the index by one. Choose the guard to match
what should happen if the lengths differ.

| Guard | If the array is shorter | If the array is longer |
| --- | --- | --- |
| `i < output.Length` | Stops with items left in the collection | Attempts to read an empty collection |
| `items.Count > 0` | Attempts to write past the end | Stops after writing the available items |

The verifier tracks how many entries remain and what each written
position contains. For a [priority queue](#priority-queues), it tracks
which insertion produced each output. When the elements are job IDs,
check that the IDs are in range, distinct and in nondecreasing priority
order. Equal priorities can appear in either order.

See the [C# tests](../../tests/csharp/QueueDrains.cs) for a partial
drain, a queue with a size limit and a job schedule. The
[F# tests](../../tests/fsharp/QueueDrains.fs) cover copying a queue and
ordering unsigned priorities.

The [C# composition tests](../../tests/csharp/LoopComposition.cs) show
how to drain a queue in two parts and how to use two collections in
one method. The [F# examples](../../tests/fsharp/LoopComposition.fs)
save an input value before clearing the array and pass a stack through
two helpers. These proofs start with a locally created collection.
A collection supplied by an unknown caller still has unknown contents.
This inference covers separate loops, excluding nested fills and drains.

## Priority queues

A scheduler has two jobs. The smaller priority value wins. If the
priorities match, either job is eligible. This spec checks that reading
the next job leaves it available for removal and that one job remains.

```csharp
[Prove, NoThrow]
static bool Schedule(int first, int second)
{
    var jobs = new PriorityQueue<int, int>();
    jobs.Enqueue(1, first);
    jobs.Enqueue(2, second);
    int next = jobs.Peek();
    return jobs.Dequeue() == next && jobs.Count == 1 &&
        (first == second || next == (first < second ? 1 : 2));
}
```

The [framework contract](https://learn.microsoft.com/en-us/dotnet/api/system.collections.generic.priorityqueue-2?view=net-10.0)
leaves the order of tied jobs unspecified. DotNetProve checks the claim
for every choice of minimum. Without a change to the queue, a second
read sees the same choice. If a possible failure depends on a tie, the
verifier looks for an input with a unique minimum. If it cannot confirm
the failure, the claim stays open. To require a particular order,
supply distinct priorities or prove a rule that handles a tie.

| Operation | What the verifier checks |
| --- | --- |
| `new()`, `new(capacity)` | The queue starts empty. A negative capacity throws `ArgumentOutOfRangeException`. |
| `Enqueue`, `Count`, `Clear` | Each insertion adds one entry, including duplicates. Clearing removes all entries. |
| `Peek`, `Dequeue` | Read the minimum or remove it. Either throws `InvalidOperationException` on an empty queue. |
| `TryPeek`, `TryDequeue` | Return the element and its priority together. An empty queue gives `false` and two zeros. |
| `EnqueueDequeue` | Insert before choosing the minimum. On an empty queue this returns the new element. |
| `DequeueEnqueue` | Remove the old minimum before inserting. This requires a nonempty queue. |

Create the queue locally. Both type arguments can be `int`, `uint`,
`long` or `ulong`. The priority can also be an `(int, int)` pair in C#
or a `struct (int * int)` in F#. The default comparer orders signed
first fields, then signed second fields. With `(deadline, index)` as
the priority, the earlier index wins a deadline tie. Equal pairs
still have no guaranteed order.

Aliases share the same contents. The verifier tracks
the entries added along each path. A queue supplied as an input, a
constructor taking a comparer or a source, and an unknown set of entries
after a loop or call are unsupported. The model omits backing storage,
capacity growth and resource exhaustion. See the
[C#](../../tests/csharp/PriorityQueues.cs) and
[F#](../../tests/fsharp/PriorityQueues.fs) tests.

### Filling a priority queue in a loop

Suppose each job's position is its ID and the value at that position
is its deadline. The scheduler should return `-1` if there are no jobs.
Otherwise it should return a valid ID with the earliest deadline.
Several jobs can share that deadline.

```csharp
static int NextJob(int[] deadlines)
{
    var jobs = new PriorityQueue<int, int>();
    for (int i = 0; i < deadlines.Length; i++)
        jobs.Enqueue(i, deadlines[i]);
    return jobs.TryDequeue(out int job, out _) ? job : -1;
}

[Prove, NoThrow, NoOverflow]
static bool EarliestJob(int[] deadlines)
{
    int job = NextJob(deadlines);
    if (deadlines.Length == 0) return job == -1;
    return 0 <= job && job < deadlines.Length &&
        Contract.ForAll(0, deadlines.Length, i => deadlines[job] <= deadlines[i]);
}
```

After `i` iterations, the queue contains one entry for each position
from zero through `i - 1`. The verifier checks that it starts empty,
that each call inserts the expected pair and that the index advances.
It uses the values at insertion time, so changing the array afterwards
leaves the queued priorities intact. A removal takes one entry, even
when another entry has the same value and priority.

Try changing the call to `jobs.Enqueue(i, i)`. With deadlines `[1, 0]`
it selects job zero, although job one is due first.

Use an empty local queue and a local counter that increases by one.
An optimized loop can start at zero or a nonnegative array offset
and stop before an exclusive integer bound or the array length. Each
iteration must unconditionally enqueue one item. The element and each
priority field may come from the index, a fixed integer or an array
read at that index. For parallel arrays, make
sure each read is in range. The verifier checks subsequent peeks,
insertions and removals, including a second loop that
[drains into an array](#draining-a-collection-into-an-array). The fill
rule requires an insertion on every iteration.
A short replay can confirm a suspected failure. If the replay cannot
confirm it, the claim stays open.

See the [C# tests](../../tests/csharp/PriorityLoops.cs) for parallel
arrays, duplicate jobs and aliasing, and the
[F# tests](../../tests/fsharp/PriorityLoops.fs) for the same scheduler
and unsigned 64-bit deadlines.

### Keeping the highest scores

A queue removes the **smallest** priority first. To keep the highest
score, enqueue the new job and then remove the minimum whenever there
are two jobs. The surviving job has a score at least as high as every
score seen so far. Either job may survive a tie.

```csharp
static int BestJob(int[] scores)
{
    var jobs = new PriorityQueue<int, int>();
    for (int i = 0; i < scores.Length; i++)
    {
        jobs.Enqueue(i, scores[i]);
        if (jobs.Count > 1) jobs.Dequeue();
    }
    return jobs.Count == 0 ? -1 : jobs.Peek();
}

[Prove, NoThrow, NoOverflow]
static bool HighestScore(int[] scores)
{
    int job = BestJob(scores);
    if (scores.Length == 0) return job == -1;
    return 0 <= job && job < scores.Length &&
        Contract.ForAll(0, scores.Length, i => scores[i] <= scores[job]);
}
```

Try changing the limit from one to two. For scores `[1, 0]` both jobs
remain and `Peek()` returns job one, which has the lower score. Removing
the previous job before inserting the next one also fails on this input.

For a general limit, use the same counted loop and follow each enqueue
with `if (jobs.Count > limit) jobs.Dequeue();`. The limit can be a
constant or an integer that stays fixed during the loop. A nonpositive
limit discards every job. A limit larger than the input keeps all jobs.
The verifier checks that every retained priority is at least as high
as every discarded priority. It tracks input positions separately, so
equal scores still count as separate entries.

The [C# tests](../../tests/csharp/PriorityLoops.cs) check the count for
any integer limit and the two highest scores at distinct positions for
a limit of two. The [F# tests](../../tests/fsharp/PriorityLoops.fs) also
cover unsigned scores. Start with an empty local queue. Loops that use a
removal to compute the next entry or vary the limit need a different argument.

### Summing the largest entries

Suppose each job pays a fee and there are only so many slots. Use
`Prove.SumLargest(fees, length, slots)` to describe the total for the
highest-paying jobs in the first `length` entries. The result is an
`Int64`. Equal fees count separately. A nonpositive slot count gives zero
and extra slots have no effect. The prefix must be within the array.

```csharp no-check reason="Excerpt from tests/csharp/PriorityLoops.cs"
static long JobRevenue(int[] fees, int slots)
{
    var jobs = new PriorityQueue<int, int>();
    long revenue = 0;
    for (int i = 0; i < fees.Length; i++)
    {
        jobs.Enqueue(fees[i], fees[i]);
        revenue += fees[i];
        if (jobs.Count > slots) revenue -= jobs.Dequeue();
    }
    return revenue;
}

[Prove, NoThrow, NoOverflow]
static bool RetainedRevenue(int[] fees, int slots) =>
    JobRevenue(fees, slots) == Prove.SumLargest(fees, fees.Length, slots);
```

Use the same signed `int` for the element and its priority. The verifier
checks that the total starts at zero and that each step adds the new fee
and subtracts the actual eviction, even when the new job loses immediately.
For example, with one slot and fees `[3, 7]`, adding back the eviction
would report 13 instead of 7.

For arrays of up to four entries the verifier can also evaluate the
specification by sorting the prefix directly. For larger inputs it relates
the marker to a recognized scan over the same array contents. Arbitrary
identities about the sorted entries may remain unresolved.

A loop can also keep the maximum over full prefixes. In the
[C#](../../examples/algorithms/MaxScore/Proof.cs) and
[F#](../../examples/algorithms/MaxScore/Proof.fs) examples, `PrefixScores`
checks that the returned score bounds every eligible prefix and is attained
by one of them. Each score uses the retained total and the current weight.
This check works for any ordering of the paired inputs.

### Repeated minimum selection

Use `Prove.SumOfRemovedMinima(values, count, eligible)` to check a
sequence of choices. Each round removes the smallest eligible value.
The earliest remaining position breaks a tie. The result is the
`long` sum of the removed values. The marker is for separate proofs
and throws at runtime.

The predicate receives the numbers of remaining entries **before**
and **after** the entry under consideration. For example, a dispatcher
can choose among the two oldest jobs and the newest arrival with
`(before, after) => before < 2 || after == 0`. An entry in both groups
is eligible once. Recompute the ranks after each removal.

Consider `[4, 1, 5, 4]` with just the two endpoints eligible. The
first 4 wins the tie and exposes 1. Two removals therefore cost 5.
Choosing the last 4 first would instead cost 8. See the
[C#](../../tests/csharp/PriorityLoops.cs) and
[F#](../../tests/fsharp/PriorityLoops.fs) checks.

Use a read-only predicate, a whole `int[]` and a count between zero
and the array length. There must be an eligible entry in each requested
round. For a known length up to six the verifier simulates the choices
directly, including rules that select interior positions.

For symbolic sizes the verifier can check a counted loop with two
priority queues of original indices keyed by `(value, index)`. Fill them
from disjoint ranges at the ends of the array. The groups can have
different sizes. Each round must remove a minimum, replenish that
side if there is an unseen entry and add the selected value once.
The verifier checks the initial groups, the transition on an arbitrary
round, and agreement between the predicate and the eligible ranks.
Other predicates or loop shapes may remain unresolved. A short replay
can establish a counterexample only. See
[Total Cost to Hire K Workers](../leetcode/total-cost-to-hire-k-workers.md).

## Dictionaries, maps and sets

The prover tracks which keys are present, the value at each key and the collection's
count. For example, the second insertion below succeeds exactly when the keys differ.

```csharp
[Prove]
static bool Unique(long x, long y)
{
    var s = new HashSet<long>();
    bool first = s.Add(x);
    bool second = s.Add(y);
    return first && second == (x != y) && s.Count == (x == y ? 1 : 2) && s.Contains(x) && s.Contains(y);
}
```

| Collection | Supported operations |
| --- | --- |
| Dictionary | `Count`, `ContainsKey`, indexer get/set, `Add`, `TryAdd`, `TryGetValue`, `Remove`, `Clear` |
| HashSet | `Count`, `Contains`, `Add`, `Remove`, `Clear`, [set algebra and comparisons](#hashset-algebra) |
| F# Map | count, isEmpty, containsKey, add, remove, find, indexer, tryFind, equality and forall |
| F# Set | count, isEmpty, contains, add, remove, union, intersect, difference, subset and superset checks, structural equality |

Key and value types:

- Keys can be integers through 64 bits, enums, bools, chars or strings.
- Values can also be `Half`, `float` or `double`.
- Dictionary `out` parameters require scalar values, meaning single values such as
  numbers.

These fail the proof: adding a dictionary key twice, reading a missing key with the
indexer, a null dictionary key and a negative capacity.

Unsupported: custom comparers, iteration, and collection operations inside quantified
predicates, which are the conditions you pass to `Contract.ForAll` or `Contract.Exists`.
The exception is reading a dictionary with numeric keys and values through
`ContainsKey`, the indexer getter or `Count`. See
[dictionaries in loops](#dictionaries-in-loops).

See the [C#](../../tests/csharp/Collections.cs) and
[F#](../../tests/fsharp/Collections.fs) tests.

### Dictionary and HashSet parameters

Use the default or capacity constructor for `Dictionary<TKey,TValue>` and `HashSet<T>`.

For a parameter, promise that callers use the default comparer, the rule that decides when
two keys are equal. Write `[DefaultComparer] Dictionary<int,int> d` in C#, or
`[<DefaultComparer>] s: HashSet<int>` in F#. The prover skips mutable inputs without that
promise.

Two parameters of compatible types can be the same collection. A change through either
reference then affects both.

A method or loop can have a `Prove.Modifies` declaration that names only arrays. It then
cannot write to a collection it received on entry. It can still create and fill a new
one.

### What an update does

- Assigning through a dictionary's indexer replaces an existing value.
- `TryAdd` with an existing key returns `false` and leaves the value alone.
- An unchanged count therefore does not show that the dictionary was untouched. Use
  `Prove.Modifies` to check which writes are allowed.

To check a saved object after its entry is replaced or removed, see
[Borrow a dictionary value](../how-to/borrow-dictionary-values.md). That experimental
ownership check also covers mutable reference values.

### Counts and memory

- When an operation returns successfully, the count of the resulting `Dictionary` or
  `HashSet` must fit in a nonnegative `Int32`. The prover checks the result of each
  update. A new key needs room for another entry, while a replacement can keep the same
  count.
- The model omits backing storage and resizing. A proof does not guarantee that enough
  memory is available for the operation.
- For a collection parameter, the count covers at least the distinct keys found on entry.
  For bools and 8- or 16-bit keys, each distinct missing key also lowers the maximum
  count.
- The solver leaves other entries unspecified. A reported count alone may not be enough to
  reconstruct a counterexample.
- [Replay](../topics/replay.md), which runs a counterexample against the real code, skips
  non-null collection parameters. Specs that build their own collections can be replayed.

### Dictionaries in loops

An optimized C# loop that builds an index with `seen[nums[j]] = j` can use
[automatic loop invariants](../topics/loops.md#dictionary-lookups-in-a-loop). A loop
invariant is a fact that holds before the loop and after every iteration. This also covers
a lookup that returns on a match before each insertion.

When the array length is known and the final loop test fits the execution budget, the
prover runs the scan exactly. This preserves the number of distinct keys for inputs such as
`[1, 2]` and `[1, 1]`. The automatic bound on `Count` alone cannot tell these inputs apart.

You can also write the invariants yourself, for a dictionary with supported numeric keys
and values. The prover then checks the loop body with an arbitrary dictionary that satisfies
them. Aliases refer to the same dictionary.

- State the facts you need about membership, stored values and `Count` separately.
- At the start of each iteration the count is nonnegative. Zero excludes every key, but a
  positive count alone does not say which keys are present.
- Use `ContainsKey`, the indexer getter and `Count` in invariants and in `Contract.ForAll`
  or `Contract.Exists` predicates.
- Guard an indexer read with a membership test, unless the key is already known to exist.
- Keep `TryGetValue` in the loop body, because it writes its output argument.

See the [Two Sum proof](../topics/loops.md#dictionary-lookups-in-a-loop).

### F# Map and Set

Updates to an F# `Map` or `Set` produce a new value and leave the original unchanged. You can
start from a parameter, an empty collection, `Set.singleton`, or a list literal with
`Map.ofList`, `Set.ofList` or `set`.

```fsharp
[<Prove>]
let tryFind (m: Map<int,int>) k =
    match Map.tryFind k m with
    | Some v -> m.ContainsKey k && m.[k] = v
    | None -> not (m.ContainsKey k)
```

`Map<string,string>` works as an argument, and as an immutable record field in a Boolean spec
or workflow state. Use `Map.tryFind`, `Map.containsKey`, `Add` and a guarded indexer. String
keys compare by content.

You can keep a single-case reference union such as `SongId of string` as a
map key. The prover uses the wrapped string or integral value and requires
the generated comparison. A phantom parameter such as the tag in
`Id<SongTag>` can distinguish IDs if the payload itself is independent of
the tag. For lookups and updates, values can also be these IDs or immutable
F# reference records with scalar, string or wrapped ID fields. Use concrete
type arguments for generic record values, such as `Noted<int>`. A successful
`Map.tryFind` establishes that the key exists. For `Map<Id<string>, Request | null>`,
the result can still be `Some null`. For a record `Noted<'t>` with a field
`Note: 't`, a lookup in `Map<string, Noted<string | null>>` can return a
record whose `Note` is null. Check the nullable value before using it.
Whole-map equality and `Map.forall` still require simpler entries.

For generic records, the prover reads nullable type arguments from the
input signature. A constructor call can lose that information in IL.
If a generic field could receive null and its annotation is unavailable,
the prover can skip the check with an erased nullability diagnostic.
The [nullable record tests](../../tests/fsharp/Nullable.fs) cover this case
and writes through a record parameter with a known annotation.

For integral keys, guard `Map.minKeyValue` and `Map.maxKeyValue` against
an empty map. Each returns a key and its associated value.

```fsharp
[<Prove>]
let lowestKey (m: Map<int64, string>) k =
    Map.isEmpty m || not (m.ContainsKey k) || fst (Map.minKeyValue m) <= k
```

The [queue specs](../../tests/map-contracts-fsharp/Queue.fs) take the ID at
the lowest position and look it up in a second map of requests.

The [radio example](../../tests/radio/Radio.fs) has two specs with such a map:

- `mapCopy` checks that one key is replaced and that another key keeps its value. The original
  map retains its contents.
- `registered` checks the value after a command.

For integer or string keys and values, use `=` to compare all bindings.
For example, put the comparison in a helper and pass it the result
from `Ensures`. This also keeps F# compiler temporaries local to the helper.

```fsharp
open System.Diagnostics.Contracts

type Entry = { Key: string; Value: string }
type Book = { Count: int; Items: Map<string, string> }

let updated (e: Entry) (b: Book) (after: Book) =
    after.Items = Map.add e.Key e.Value b.Items

let update (e: Entry) (b: Book) =
    Contract.Ensures(updated e b (Contract.Result<Book>()))
    { b with Items = Map.add e.Key e.Value b.Items }
```

The postcondition promises the new binding and preserves every other key.
Use `Map.forall` with a read-only two-argument predicate to check only
the bindings present in one map. An empty map satisfies every predicate.
Make the predicate safe on every entry. The prover can check an entry even
if an earlier one would have stopped the scan.

For Boolean, byte and signed byte keys, the prover counts every present key.
For larger domains, `Map.forall` requires a distinct present key for each
entry in `Count`. For example, if every integer key equals zero, the map
has at most one entry. A counterexample can display only some of the keys.

Under `NoAlloc`, the prover treats map equality as a potential allocation.
The prover skips equality for maps with floating-point values. A map
containing `Double.NaN` can compare unequal to itself.

The [map tests](../../tests/map-contracts-fsharp/Specs.fs) show both forms
in contracts. `copy` also checks `obj.ReferenceEquals` for an unchanged map
field copied between records. Equality by reference can be skipped after
a map update.

A counterexample can show bindings looked up in an input or record field.
For example, `smallValues` fails when the value at `"a"` is at least 10.
In `map [(-1, -7); ...]` the dots stand for additional entries. A lookup
after an update still shows the original input binding. When there is no
observed binding, the report can show only the count or omit the entries.

### HashSet ownership

For the experimental [HashSet ownership check](../how-to/borrow-sets.md), mark a parameter:

- `[Borrowed]` for reads
- `[BorrowedMut]` for edits
- `[Owned]` to transfer the set

A merge that can keep mutable references consumes the source, so you can't use the source
afterwards. Check membership separately, with the algebra below.

### HashSet algebra

Set algebra means combining whole sets, for example keeping only the IDs that are in both. For
a worked example with two references to the same object, follow
[the application register guide](../how-to/check-hashset.md).

Use `IntersectWith` when applicants must also be eligible. Save the expected membership before
changing the set. The spec takes an arbitrary `id`, so it checks that every qualifying applicant
stays and everyone else leaves.

```csharp
[Prove]
static bool EligibleApplicants(
    [DefaultComparer] HashSet<int> eligible,
    [DefaultComparer] HashSet<int> applicants,
    int id)
{
    Prove.Assume(eligible != null && applicants != null);
    Prove.Assume(eligible.GetType() == typeof(HashSet<int>));

    bool qualifies = applicants.Contains(id) && eligible.Contains(id);
    applicants.IntersectWith(eligible);
    return applicants.IsSubsetOf(eligible)
        && applicants.Contains(id) == qualifies;
}
```

Both parts of the result are needed. A subset check alone would allow clearing the entire set.
Replacing `IntersectWith` with `UnionWith` also breaks the rule. For eligible IDs `{1, 2}` and
applicants `{2, 3}`, the union keeps applicant 3, who isn't eligible.

| Operations | What they do |
| --- | --- |
| `UnionWith`, `IntersectWith`, `ExceptWith`, `SymmetricExceptWith` | Update the set you call them on. Aliases see the update. |
| `IsSubsetOf`, `IsProperSubsetOf`, `IsSupersetOf`, `IsProperSupersetOf`, `Overlaps`, `SetEquals` | Compare contents. |
| `==` | Asks whether two references are the same object. |

Both `s.ExceptWith(s)` and `s.SymmetricExceptWith(s)` empty the set. Use
`new HashSet<int>(s)` for an independent copy.

#### Which sources you can pass

- The argument, or the source of a copy, can be an exact `HashSet<T>`. A subclass can change
  enumeration or the count exposed through an interface, even with the default comparer.
- A set made with `new HashSet<T>` already has the exact type. For an input used as a source,
  establish its runtime type as in the spec above, when the application guarantees it.
- A set source needs no bound on its number of elements.
- Integral arrays, and exact numeric lists with supported integral keys, can also supply the
  elements when their length is proven to be at most eight. Duplicates count once, even in a
  symmetric difference.
- General `IEnumerable<T>` sources and custom comparers are unsupported.

#### Limits of set algebra

- The model checks set contents and logical writes on successful return.
- A `HashSet<T>` that is actually created must fit in a nonnegative `Int32` count. Intermediate
  sizes used by comparisons such as `SetEquals` can be larger.
- The model omits capacity and resizing. A proof does not guarantee that a large allocation
  succeeds. Under `NoAlloc`, algebra calls are conservatively treated as potential allocations.
- Up to ten independent input sets per key type are supported.
- Mutable inputs can be the same object in different combinations. A separate limit of 64
  such arrangements can apply sooner.

See the [HashSet tests](../../tests/csharp/HashSetChecks.cs).

### F# set algebra

Try the [beneficiary selection guide](../how-to/check-beneficiaries.md) to trace one batch and
find a missing eligibility check.

Suppose an applicant must be eligible and must be absent from the exclusion list. Represent people
by stable IDs. The following proof checks both directions of the rule for any ID, including one
absent from every set.

```fsharp
let beneficiaries (eligible: Set<int>) applied excluded =
    Set.difference (Set.intersect eligible applied) excluded

[<Prove>]
let exactBeneficiaries eligible applied excluded id =
    let paid = beneficiaries eligible applied excluded
    let qualifies =
        Set.contains id eligible && Set.contains id applied &&
        not (Set.contains id excluded)
    Set.contains id paid = qualifies

[<Prove>]
let noNewBeneficiaries eligible applied excluded extra =
    let before = beneficiaries eligible applied excluded
    let after = beneficiaries eligible applied (Set.union excluded extra)
    Set.isSubset after before
```

- `exactBeneficiaries` says that an ID is paid exactly when it qualifies. Replacing the
  intersection in `beneficiaries` with a union breaks it. For example, with eligible IDs `{1, 2}`,
  applicants `{2, 3}` and no exclusions, ID 3 would receive a benefit without being eligible.
- `noNewBeneficiaries` checks that adding exclusions cannot add beneficiaries. On its own it is
  too weak, because a function that always returned an empty set would pass.

#### Operations

- Use `Set.isSubset` or `Set.isSuperset` when equality is allowed. The `isProperSubset` and
  `isProperSuperset` variants require a difference.
- The corresponding instance methods work too, as do `+` for union, `-` for difference and F#
  structural `=` and `<>`.
- Equal counts alone do not imply equal sets.
- Conversion with `Set.ofList` still requires a list literal.

#### How many sets you can combine

The prover tracks each named key. It counts the remaining keys by which inputs contain them. For two
sets, this accounts separately for keys in both inputs and for keys unique to each one. Each
additional independent input doubles the number of combinations.

Algebra supports up to ten input sets per key type in a proof. This limit counts input sets, not
elements. Intermediate results can be reused and combined.
