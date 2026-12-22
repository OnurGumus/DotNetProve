# Supported code and limitations

| I need to check | Where to look |
| --- | --- |
| What a call can change | [Ownership](how-to/check-ownership.md), [immutable data](#preserving-immutable-data-across-calls), [field writes](#inferring-field-writes-across-calls) |
| Which objects can be shared | [Objects](#objects-and-types), [borrowed results](#fresh-and-borrowed-results), [object limits](#following-object-references) |
| Collection operations | [Arrays and spans](#arrays-and-spans), [array loans](specs.md#borrow-array-elements-and-slices), [returned spans](specs.md#return-a-span-tied-to-an-array), [span arguments](how-to/borrow-spans.md), [lists](#lists), [dictionaries, maps and sets](#dictionaries-maps-and-sets) |
| F# data and functions | [Functions](#f-functions-and-computation-expressions), [lists, options and results](#f-lists-options-and-results), [active patterns and Choice](#f-active-patterns-and-choice) |
| Values and limits | [Strings](#strings), [floating point and decimal](#floating-point-and-decimal), [other limits](#other-limits) |

## How proofs work

DotNetProve reads compiled IL, runs a spec on symbolic inputs and translates the paths into
formulas for [Z3](https://github.com/Z3Prover/z3). It can inline methods from the project and
`System.Private.CoreLib` or use a method's verified contract. Bit vectors model integer
overflow, `MinValue / -1` and shifts. Floating-point and decimal operations have their own
rounding rules.

[ConcurrentProve](concurrency.md) checks two to four calls under sequential consistency
for every allowed combination of `int` and `bool` inputs, with a bounded
exploration budget. [Async workers](concurrency.md#async-workers) can
suspend at `Task.Yield()` and resume with their saved locals.
[Partial-order reduction and exact state merging](concurrency.md#reducing-the-number-of-schedules)
avoid redundant work. Ordinary proofs assume sequential execution. See [the concurrency limits](concurrency.md#what-the-proof-covers)
before interpreting a passing check as evidence about a race.

## Objects and types

DotNetProve models scalars, enums, spans, arrays, structs, classes,
C# and F# records and unions, nulls and closed class hierarchies
(including C# 15 `closed class`). It supports contracts, object invariants,
bounded loops and [loops proved by induction](proofs.md#loop-invariants-and-termination).

**Check the assembly that defines the type.** The prover checks constructors
and factories in the specs assembly. It trusts invariants and private F#
union cases in referenced assemblies. Prove those assemblies separately.

### Preserving immutable data across calls

**Can another reference change the value you saved?** Suppose a helper
edits a draft quote. If the draft and original share a line, both see the
edit. [Run the ownership example in C# or F#](how-to/check-ownership.md).

| What you have | What stays fixed | What can still change |
| --- | --- | --- |
| F# `let selected = ledger` | Which ledger `selected` names | A mutable field such as `selected.Posted` |
| C# `readonly` reference field | The reference after initialization | The object it points to |
| `IReadOnlyList<T>` over an array | The interface offers reads only | The owner can replace an element |
| `ReadOnlySpan<char>` over a `char[]` | The span gives read access to a range | A write to the array can change a character |
| `string` | Every UTF-16 code unit | A variable can be reassigned if its binding allows it |

For a string, `text.AsSpan()[i]` and `text[i]` agree for every valid index.

#### When a caller can keep a fact

A helper can update a ledger while the original request keeps its
amount. The prover needs to account for the helper's writes and verify
that the request is **deeply immutable**. It checks three things.

1. **Type.** A reference record or class must be sealed, non-generic
   and derived directly from `object`. The prover checks all cases of
   supported F# reference unions.
2. **Fields.** Every instance field must be read-only after initialization.
   Compiler-generated C# `init` accessors qualify. Calling an initializer
   still counts as a write.
3. **Contents.** Primitive values, strings and enums qualify. For F#
   options, value options, results and lists, the payloads must qualify
   too. An array, writable field or unknown implementation blocks inference.

The prover visits recursive types once per traversal and checks every
branch before accepting a cycle. The [object limit](#following-object-references)
applies to the references a method follows.

Examples in the test suite include a [C# invoice](../tests/immutability/Frames.cs),
an [F# request](../tests/fsharp/Records.fs) and an [F# customer history](../tests/immutability-fsharp/Frames.fs).

#### When two branches pick the same object

`let selected = if flag then left else right` can select the same ledger
on both paths. If both choices are non-null, the result is non-null.
Guard a nullable choice before reading a field.

- **Reassignment.** F# requires `let mutable` to reassign a local. An
  ordinary C# local allows reassignment. The prover follows stores in
  the compiled IL. In Release, [`fixedBinding` and `neverRebound`](../tests/immutability-fsharp/Frames.fs)
  compile to identical IL.
- **Mutation.** In [`branchAliases`](../tests/immutability-fsharp/Bindings.fs),
  writes through `alias` and `selected` accumulate on the same ledger.
  See also [bindings inside loops](proofs.md#loop-invariants-and-termination).

### Inferring field writes across calls

To predict which fields keep their values, follow each write back to the
object the caller passed. The prover tracks direct calls, setters, locals
and possible targets on each branch.

| Example | What can change? | What the caller keeps |
| --- | --- | --- |
| [Credit a ledger](../tests/immutability-fsharp/Effects.fs) | The ledger balance | The ledger tag and the customer's fields |
| [Post to the same account](../tests/immutability/Effects.cs) | Both the source revision and destination balance | The account tag |
| [Write through a holder](../tests/immutability-fsharp/Effects.fs) | `branch.Holder.Account.Balance` | The account reference and its tag |

#### Check the object that receives the write

Two distinct holders can share an account. Compare their **accounts**
when checking that a credit leaves the other balance alone. The prover
follows reference fields and simple getters on sealed classes and F# records.

- [`nestedAlias`](../tests/immutability-fsharp/Effects.fs) shows two holders sharing an account.
- [`NestedDirectAlias`](../tests/immutability/Effects.cs) passes that account as a separate argument too.

#### Check when the write runs

In [`inactivePreservesBalance`](../tests/immutability-fsharp/Effects.fs),
only an active customer can change the balance. An inactive customer
keeps the old value. Use a postcondition to specify the new balance on
the active path. If the helper chooses between two distinct accounts,
the other account keeps its balance.

Supported conditions include direct Boolean tests and 32-bit integer
comparisons against arguments, constants and scalar fields, including
simple getters. The prover follows these conditions through direct helper
calls. It keeps a condition only when every path to the write requires
it. If an earlier store could have changed a field through an alias,
a later test of that field cannot rely on its entry value. In
[`NestedGuardAlias`](../tests/immutability/Effects.cs), changing
`control.Tag` enables a write guarded by `holder.Account.Tag` when
`control` is that account.

An unrecognized condition leaves the write possible. The same analysis
can preserve fields across [annotated loop iterations](proofs.md#loop-invariants-and-termination)
when the guard stays stable. Replacing a reference along the path, an
unknown receiver, open dispatch, an indirect write, a loop inside a
helper or a recursive call can force the prover to
forget whole objects or all writable memory. Existing `Pure` and
[`Prove.Modifies`](proofs.md#array-frame-conditions) checks still apply.

### Fresh and borrowed results

[Check ownership of a copy in C# and F#](how-to/check-ownership.md)
walks through a draft that shares a mutable line with the original quote.
To prevent reuse after a handoff, try the experimental
[`[Owned]` and `[BorrowedFrom]` checks](specs.md#checking-ownership-transfers).

A stable F# `let` binding can hold a new record or a reference to someone
else's record. The difference matters when the caller writes through it.
In this example the two local bindings have the same type.

```fsharp
open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

type Account = { mutable Balance: int; Tag: int }
type Holder = { Account: Account }

[<MethodImpl(MethodImplOptions.NoInlining)>]
let freshAccount (source: Account) =
    Contract.Ensures(Contract.Result<Account>().Balance = source.Balance)
    { source with Tag = 1 }

[<MethodImpl(MethodImplOptions.NoInlining)>]
let borrowAccount (holder: Holder) =
    Contract.Requires(true)
    holder.Account

[<Prove>]
let update (holder: Holder) =
    let before = holder.Account.Balance
    let copy = freshAccount holder.Account
    let alias = borrowAccount holder
    copy.Balance <- 0
    let preserved = holder.Account.Balance = before
    alias.Balance <- 7
    preserved && holder.Account.Balance = 7 && copy.Balance = 0
```

Here `NoInlining` keeps both contracts in their own methods in a Release build.
Writing `copy.Balance` leaves the original balance alone. Writing
`alias.Balance` changes `holder.Account.Balance`. The prover infers these
identities from the helpers' compiled bodies even when their contracts
say nothing about identity. In [the F# tests](../tests/immutability-fsharp/Ownership.fs),
`ownedCopy` also checks that two calls produce independent records.
Use a postcondition to specify which values a new record contains.

The same helper can return a new object on one branch and an argument
on another. In [the C# example](../tests/immutability/Ownership.cs),
`CopyOrBorrow(account, copy)` returns the original exactly when `copy` is
false. If the prover cannot interpret a test, it keeps all possible
origins. Two different arguments or fields can still share one object.

#### Copies that share a child

A fresh outer record can still share a mutable child. In
[`deactivate`](../tests/immutability-fsharp/Ownership.fs),
`{ source with Active = false }` creates a distinct holder and copies the
reference to `source.Account`. Writing `copy.Account.Balance <- 7` changes
the original account. The `shallowSharesChild` counterexample starts with
a balance of 1 and shows why expecting it to stay 1 is wrong.

In the same file, `copyHolder` chooses between the original account and a
fresh account. The caller proves that the balance stays unchanged on the
deep-copy path. The prover also follows the account through another
record in `twoLevels`. In [the C# tests](../tests/immutability/Ownership.cs),
`MakePair` can put the **same new account** in two fields. Updating the
left account then changes the right one, while a separate call to
`MakePair` produces independent accounts.

#### Replacing a child before returning

In [`makeWallet`](../tests/immutability-fsharp/Ownership.fs), both
`Current` and `Original` initially refer to the caller's account.
A second `let` binding names the same new wallet. When `separate` is
true, the factory replaces `Current` through that alias. Writing
`wallet.Current.Tag` then leaves the original account alone. When
`separate` is false, the same write changes both views of the account.
The prover follows this choice through another call in `ownedWalletFrame`.

A reference saved before a replacement still names the old child. In
[`RelinkAndWrite`](../tests/immutability/Ownership.cs), the saved
reference receives a tag update and the new child receives a balance
update. Those writes can still reach the same account if the caller
passes it twice.

This inference covers direct contracted calls returning sealed classes
or records without an object invariant. A borrowed result can come from
an argument or a stable field path. A fresh object can contain scalar
fields and references to other sealed objects. Its simple local constructor
must initialize every reference field directly from a parameter. The
factory can replace a reference by a direct field assignment or a simple
setter when the receiver resolves to one fresh allocation.

#### Storing a reference in a caller's object

A fresh account can become shared before the factory returns. In
[`publishCopy`](../tests/immutability-fsharp/Ownership.fs), the factory
creates an account, calls `install wallet copy` to store it in
`wallet.Current`, then returns `copy`. Both paths lead to the same account.
Writing `copy.Tag <- 7` changes `wallet.Current.Tag` to 7. The old account
keeps its tag, even if both wallet fields originally pointed to it.

The destination matters. In `buildLocal`, the same `install` call updates
a wallet that the factory just created. The caller first sees that wallet
through the return value. In `refresh`, the helper returns nothing and
the caller gets the new account through the field alone. Each call to
`refresh` puts a different account in the wallet.

#### When a helper can skip the assignment

In [`offerCopy`](../tests/immutability-fsharp/Ownership.fs), the helper
always returns a new account. It calls `installIf wallet copy enabled`,
which stores the copy in the wallet only when `enabled` is true.
The caller in `conditionalEscape` saves the old account, calls the helper
and writes through the result.

| `enabled` | What `wallet.Current` names after the call | Effect of writing `copy.Tag` |
| --- | --- | --- |
| `true` | The returned copy | The new tag is visible through the wallet. |
| `false` | The original account | The wallet still shows the original tag. |

The prover follows the decision through direct calls. In
[`ConditionalGuard`](../tests/immutability/Ownership.cs), an early return
keeps the old account when its tag is zero or negative. In
`ConditionalComparison`, the helper saves a comparison in a Boolean local
and passes that decision to another helper. When the prover cannot
resolve a condition, it keeps both possible references. For example,
`ConditionalUnknown` proves that the field names either the old account
or the proposed replacement, even though the prover cannot interpret
the bit test that selects between them.

#### Reading between reference assignments

In [`replaceTwice`](../tests/immutability-fsharp/Ownership.fs), the
helper installs a fresh account, saves `wallet.Current` in a local and
then conditionally installs a different account. The local still names
the first account. In `linksBetweenWrites`, writing through that local
changes the wallet's current tag only when the second assignment was
skipped.

The same rule lets [`swap`](../tests/immutability-fsharp/Ownership.fs)
exchange two fields. It saves the first account, assigns the second
account to the first field, then puts the saved account in the second
field. Both original references survive the swap.

Two arguments can name the same object. In
[`Transfer`](../tests/immutability/Ownership.cs), the helper assigns
`next` to `first.Left`, reads `second.Left`, then assigns `first.Right`
to `second.Left`. It returns the reference it read between the writes.

| Arguments | Returned reference | Final `first.Left` | Final `second.Left` |
| --- | --- | --- | --- |
| Same object | `next` | `first.Right` | `first.Right` |
| Distinct objects | Original `second.Left` | `next` | `first.Right` |

The prover follows reference assignments on known argument objects and
local allocations through direct helpers, branches and simple property
accessors. Each assignment needs a single identifiable receiver in the
helper. Unknown reference origins or analysis limits can force the
prover back to the ordinary contract model. This inference does not
enforce exclusive access or restrict the lifetime of an alias.

#### Combining reference and scalar writes

A helper can replace a child and update fields on both the old and
new children. In [`postReplacement`](../tests/immutability-fsharp/Ownership.fs),
the helper saves `wallet.Current`, writes the saved account's tag,
optionally installs `next` and then writes `wallet.Current.Balance`.

| Accounts on entry | Replace? | Whose tag can change? | Whose balance can change? |
| --- | --- | --- | --- |
| Distinct | Yes | Original | `next` |
| Distinct | No | Original | Original |
| Same account | Either | Shared account | Shared account |

The caller can prove that the other fields keep their values. To prove
the new balance is 7, it uses the helper's postcondition
`Contract.Ensures(wallet.Current.Balance = 7)`. The write analysis
identifies which fields may change. It supplies no value for a changed
scalar field.

In [`MoveAndPost`](../tests/immutability/Ownership.cs), the helper
also increments the parent's revision. Its caller can still prove
that the parent's other reference stays the same. If that reference
points to `next`, it sees the new balance too.

A helper can throw before it replaces a reference. In
[`ReplaceAfterDivision`](../tests/csharp/ExceptionExits.cs), a zero
divisor leaves the ledger pointing to the overdrawn account. The caller
breaks its invariant on that path. The prover skips reference inference
for helpers marked `[Throws]` or `[MustThrow]` because a normal return
can describe a different set of writes.

### Following object references

The prover can model four additional objects of each type by default.
A proof with one `Employee` input can therefore follow four distinct
managers and read the last manager's ID. The original employee is already
available as an input. Two properties can refer to the same object, and
separate branches of the graph can draw on the same pool.

If the prover reports `reaches more Employee objects than the 4 modelled`,
the claim remains open. To follow five managers, try this command.

```sh
dotnet prove Specs.dll --object-limit 5
```

The same setting applies separately to arrays reached through fields,
with a pool for each element type. Array lengths are unchanged. Larger
pools can increase time and memory use because a reference may point
to any compatible object. Raising the limit alone cannot prove that
every reporting chain of arbitrary length is acyclic.

### Runtime types

A `closed class` is taken as closed because C# 15 marks its constructors
`[CompilerFeatureRequired("ClosedClasses")]`, which C# 11 and later (and VB) refuse to call. A class derived from it by
an older compiler, or in IL, is outside what is checked.

[Interface contracts](specs.md#interface-contracts) check the implementations
in the specs assembly. [Base class invariants](specs.md#inherited-invariants)
apply to derived objects as well. Check the entire hierarchy together.

On .NET, interfaces stay open because `IDynamicInterfaceCastable` and COM can supply implementations
at runtime. With zerocore, the prover can enumerate the implementations of an internal interface
when the assemblies it reads cover the whole hierarchy. Public interfaces stay open.
`Array`, `Enum`, `ValueType`, delegates, `[ComImport]` types and types read from a reference assembly
also stay open because their objects can have classes missing from the metadata.

A C# `union` is a struct holding its case in an `object` field. The prover
checks each case of a `switch`, including boxed struct cases. Use C# 15
with .NET 11. For .NET 10, use a compiler with the preview features,
set `<LangVersion>preview</LangVersion>` and include
[`Union.Support.cs`](../tests/csharp/Union.Support.cs) in the project.

An explicit [`StateMachine` spec](proofs.md#guards-and-data-carrying-states)
can use a C# union for the state, the command or both. Each case needs a
known layout and a closed set of concrete types. The checker includes the
empty union in the command domain and checks the initial state and every
reachable successor, including an empty result. A boxed default struct is
still an instance of its case. See the [workflow tests](../tests/histories-data-csharp/Unions.cs).

A raw pointer to a union or to a struct containing it can change which case the union holds.
When the prover sees such a pointer, a pinned reference or a stack address converted to a pointer,
it skips proofs that depend on the union's case list.

For a class argument whose exact type is known, the prover can replay its constructors to learn
the possible values of `readonly` fields, just as it does for an object reached through a field.
It leaves a field unconstrained if an `init` accessor can set it or code can reinterpret the object
as another type. It also withholds these facts if a constructor cannot be modelled or might expose
`this` before it finishes.

## Stack addresses

For the address of a scalar local or argument in the current frame, native
conversion (`conv.u` or `conv.i`) can preserve the memory region and byte
offset. The interpreter can follow pointer addition and subtraction by an
integer and check indirect reads and writes against the slot's bounds.
For example, the [stack address checks](../tests/usage/oracle/Program.cs)
advance an `int*` by one element, move it back and read the original value.

The model has no absolute numeric address for that slot. It skips using
the pointer as a number, passing it to a method, returning it, or subtracting
two such pointers. This support does not extend to `stackalloc` or physical
field offsets in a logical struct layout.

## Linked node transformations

The [node identity check](proofs.md#linked-node-identity-and-order)
supports a static Boolean C# spec on one nullable node. Assume
`Prove.Acyclic` with a literal field name or `nameof`, save `Prove.Nodes`,
call a transformation on the original head and return `Prove.SameNodes`.
The expected sequence can combine LINQ `Take`, `Skip`, `TakeLast`,
`SkipLast`, `Reverse` and `Concat` over the same input snapshot.
Counts must be nonnegative `int` constants. Each identity may occur
at most once in the result. The [segment checker](proofs.md#reordering-chain-segments)
limits the expanded expression to 128 nodes after simplification.
This limit applies to the spec expression, independent of list length.
Use a simple class with a nullable field
of its own type. Define the transformation in the node assembly as
a static method or an instance method on a fresh stateless receiver.

After the leading shape assumptions, the checker tracks inputs,
snapshots, supported LINQ expressions and the single transformation
result through local variables. Take each input snapshot before the
call. Pure projections of saved snapshots can come before or after it.
For example, two separate `Nodes` snapshots can be combined with
`Concat` after merging disjoint sorted lists. A new snapshot of either
input after merging would observe different links and is rejected.
General branches in the spec remain unsupported apart from the
short-circuit ordering check for sorted results.

The checker supports optimized pointer loads, copies, null branches and
writes to the selected field. The simple iterative model supports a
single loop guarded by a non-null cursor and uses 64-bit logical IDs
and lengths on both target widths. For composite segment expressions,
the method may walk the chain in one read-only loop before editing links.
The prover must establish each cursor's stride and safe dereferences.
Alternatively a method can make one direct self-call per path on a
strict suffix before any link writes. Recursion requires a permutation
of the whole input and sufficient stack space. Segment boundaries and
recursive summaries use mathematical integers.

Cyclic input, simultaneous mutation of shared tails, payload operations,
object allocation within the transformation, arbitrary helper calls and
other control flow are outside this model. The prover can skip a valid
implementation if it cannot establish the inferred segment boundaries.
A skipped induction check does not establish a failing execution.

### Read-only walks with possible cycles

For a [Boolean observation of acyclicity](proofs.md#detecting-cycles-in-linked-lists),
start a static Boolean spec with `Prove.Acyclic(head, nameof(Node.Next))`
or its negation. Compare that value with the result of a single Boolean
method on the nullable input. The same class and receiver restrictions
as for linked node transformations apply. The marker throws at runtime.

The implementation may copy references, read the selected link, compare
identities, guard nulls and return early. The prover supports a single
loop with cursors whose distances from the head advance by a fixed number
of links per iteration. Starting offsets and speeds can differ. Distances
and iteration counts use mathematical integers. The checker can skip
a valid method if it cannot infer a suitable bound. Writes, calls inside
the walk, payload-dependent decisions and graphs with multiple outgoing
links are outside this model.

### Indexed queries on one chain

For a [read-only node selection](proofs.md#selecting-a-node-by-position),
assume `Acyclic`, take a `Nodes` snapshot and compare the returned
reference with `FirstOrDefault()`, `LastOrDefault()` or
`ElementAtOrDefault(index)`. An empty sequence or out-of-range index
gives null. The selected sequence can use the segment projections above.
In a read-only query the same identity can occur at multiple positions.

Use an `int` literal or a snapshot's `Count()` as the index. A count
can come from a different projection of the same snapshot. Optionally
subtract a nonnegative constant and then divide by a positive constant.
Division truncates toward zero. These operations on proof snapshots
use mathematical integers, with no list length bound. This is a logical
specification. It provides no overflow or exception guarantee for
executing LINQ `Count()` on a real sequence longer than `Int32.MaxValue`.

The method can follow the named link, test for null and use one loop
with constant strides. The prover checks inferred distances and lower
bounds on remaining nodes after every step. Writes and helper calls
are unsupported. A failed induction without a witness is inconclusive.

### Read-only queries on two chains

A [two-input node spec](proofs.md#shared-tails-in-linked-lists) takes
two nullable heads of the same type. Start with `Prove.Assume(Prove.Acyclic(...))`
on each parameter in order, naming the same field. Allow aliasing and omit
`SeparateInputs`. Save an expected reference using `Prove.Nodes` and
LINQ `FirstOrDefault` or `LastOrDefault`. The sequence can use `Intersect`,
`Union` and `Except` with `ReferenceEqualityComparer.Instance`. Specify the
node type explicitly on each set operator. Return a reference comparison
with the result of the actual method on both inputs in order.

The implementation may follow the selected link, copy pointers and
branch on null or reference equality. It can contain one loop guarded
by a pointer test. The prover can infer cursors walking a chain, optionally
crossing null once to restart at an input head. Positions and segment
lengths use mathematical integers. More complex cursor motion can leave
induction unresolved. Calls inside the implementation, payload-dependent
branches, mutations, cycles and value-based comparers are unsupported.

### Splicing disjoint sorted chains

Use the [sorted chain spec](proofs.md#merging-sorted-linked-lists) with
two nullable inputs. Assume `Acyclic` on each using the same link, then
`Disjoint`, then `Sorted` on each using the same signed `int` field.
Save `Prove.Nodes(a).Concat(Prove.Nodes(b))`, call the transformation,
and return `Sorted` on its result followed by `&&` and `SameNodeSet` against
the saved sequence. The markers are for proof builds only.

For a loop, the checker supports a fresh dummy node with a trivial default constructor
or a constructor that assigns the key and link from zero and null. It
assumes allocation succeeds. Use a single loop with a moving output
cursor and the two arguments as remaining heads. The loop can compare
signed keys, branch on references and write links. The checker exposes
the last output node and both remaining heads. It treats the rest of
each segment as an arbitrary nonempty sorted chain when present. This
covers all finite lengths. Field access inside those hidden chains,
key writes, additional allocations and helper calls are unsupported.
A failed induction leaves the claim unresolved.

For [direct recursion](proofs.md#recursive-calls-on-disjoint-chains), use
the same spec. The checker supports multiple self-calls per path without
a loop or allocation. It checks the two arguments after any link updates.
Each call must satisfy the input contract and receive fewer nodes in total
than the enclosing invocation. [Ownership tracking](proofs.md#ownership-across-recursive-calls)
allows a later call to take an earlier result or a separate chain.
The caller can use the returned chain as a whole, read its first key if
nonempty and update links outside the call's inputs. Reading or writing
links inside the returned chain, comparing its head with a saved member,
and passing overlapping inputs remain unresolved. The proof assumes
sufficient stack space.

### Sorting a single chain

Use the [single-chain sorting spec](proofs.md#sorting-a-linked-list).
Assume `Acyclic`, save `Nodes`, call the method, then check `Sorted` on
the returned head and `SameNodeSet` against the snapshot. Use a signed
`int` key field. The empty chain and singletons must be preserved.

For nested loops, allocate a fresh dummy node with a null link and
zero key. The outer loop advances the input argument one node at a time.
The inner loop moves one cursor forward from the dummy through the sorted
output without writing links. The prover exposes the cursor and its
successor and summarizes the rest by sorted segments. The splice must
preserve every output node and leave the remaining input untouched.
Reading or writing inside a hidden segment is unsupported.

For recursive sorting the checker supports an optional read-only pointer loop, one cut to
null, recursive calls on whole parts in either order and a two-input
helper on the same type. The split can be uneven. A proven singleton
can go straight to the helper. The helper must meet the
[sorted-chain requirements](#splicing-disjoint-sorted-chains) for all
disjoint sorted inputs. Both iterative and recursive helpers are supported.
The proof assumes sufficient call stack and successful allocation.
Other mutations in the caller and inspecting links after the cut are
unsupported. The spec leaves stability and running time open.

## Binary tree transformations

For [tree mirroring or preservation](proofs.md#binary-tree-identity-and-mirroring),
name two distinct nullable fields of the node type. The spec takes one
nullable root, assumes `IsTree`, saves `TreeNodes` and compares one
transformation with the snapshot. Use the same class and receiver
restrictions as [linked nodes](#linked-node-transformations).

A method can read and update the current root's links and recurse directly
on child subtrees. Local references can survive a field update or recursive
call. The proof assumes sufficient call stack. Direct field access on a
descendant, payload-dependent control flow, shared subtrees and cycles
are outside this model. A failed structural induction is unresolved.

### Trees with several child fields

The [child order proof](proofs.md#rearranging-children-at-every-node)
accepts two through eight distinct nullable instance fields of the same
node type. The field limit bounds the combinations of child presence
checked at one node. Tree depth is unrestricted. Use inline string
constants such as `nameof(Node.A)`. Supply the original fields to
`IsTree` in output slot order, snapshot with `TreeNodes`, then use
`PermutedChildren` with one source for each slot. Each source must
appear exactly once. `Mirrored` reverses the order and `SameTree`
preserves it. The same recursion and ownership restrictions apply.
The in-order predicate and ordered key updates below require binary trees.

### Child collections

For [children stored in a collection](proofs.md#trees-with-array-or-list-children),
use `IsTree(root, nameof(Node.Children))` with one non-null `Node[]` or
`List<Node>` instance field. Null slots are allowed. The shape excludes
cycles, shared nodes and shared nonempty collections. Use `TreeNodes`
before the call, then check `Mirrored` or `SameTree`. Each node keeps its
identity. The field count limit for named links does not apply to slots.

The checker supports one forward or backward index loop, array
`foreach`, or the standard C# `List<T>` enumerator with its disposal
block. The method can recurse directly on children, write the same
child back to its slot, and call `Array.Reverse` or `List<T>.Reverse`
before or after traversal. These two postconditions preserve collection
length. Custom enumerators, other exception handlers and arbitrary
reordering remain outside the induction model.
The proof assumes sufficient call stack. Small trees can supply concrete
counterexamples. Failure to establish a loop step alone leaves the claim open.

For child index addition and subtraction, `NoOverflow` uses signedness
from operands and the local receiving the result. If the types conflict
or give no evidence, both signed and unsigned results must fit. For
example, subtracting one from zero into a `uint` local wraps even if a
later addition restores the original slot. See the
[signed and unsigned edit tests](../tests/csharp/ChildEdits.cs).

### Indexed child edits

For [structural edits](proofs.md#editing-child-collections), use a nullable
root and an `int` index. Insertion and replacement take a third nullable
node. Assume `IsTree` for each tree on the same field, followed by
`DisjointTrees` when supplying a subtree. Empty arrays may be shared.
Mutable lists must be separate across the two inputs, even when empty.
The implementation can return the root or update it in place.

The verifier follows `List<T>.Insert`, `Add`, `RemoveAt`, indexed reads
and assignments through aliases. An array supports replacement at a
fixed length. A store of a different non-null node can remain unresolved
for an unsealed element type because the runtime array could require a
derived type. The proof assumes successful list growth and sufficient
stack space.

By default, check every index, including negative values. When the API
requires an existing position, use `Prove.Assume(Prove.HasChildSlot(root, index))`
before the snapshot for root removal or replacement. For insertion,
`CanInsertChild` includes the position immediately after the final slot.
Both assumptions require a non-null parent. Recursive removal checks
all indices and uses the same index at every node. It supports an edit
before or after one child loop. The proof does not cover changing list
length during iteration or recursively attaching a shared subtree.

### Subtree moves

For [subtree moves](proofs.md#moving-a-subtree), use a standalone Boolean
spec with two nullable parents, each followed by an `int` index. Start
with `IsForest` on one `List<T>` field. Each node owns a distinct,
non-null list, including empty lists. Snapshot both inputs with
`ForestNodes`, call a void transformation and check `ChildMoved`.
The proof tracks list aliases and uses the insertion position after
removal. It assumes sufficient stack and successful list growth.

Before the snapshot, use `DisjointTrees` only for genuinely separate
trees and `CanMoveChild` only when callers guarantee a legal transfer.
Otherwise the implementation must handle invalid moves without
changing either list. A cycle check may call a static read-only search
on the selected child and the non-null destination before any edits.
The helper must be on the same type as the move method. The prover
checks the helper by induction over the tree and one forward indexed
loop. A failed induction leaves the move unresolved.

This support covers edits through the two supplied parents. It excludes
shared child lists, graphs with multiple parents, parent pointers and
writes through a descendant reached by traversal.

### Tree order predicates

For [strict in-order keys](proofs.md#strict-in-order-tree-keys), assume
`IsTree` on the nullable root, save `Prove.StrictlyIncreasingInOrder`
on an instance `int` field and compare it with a Boolean method on the
root. The method can call one Boolean helper on the same type with a
node and two `long` bounds. The helper may read the current key and
links, compare signed values, branch and call itself on either child.
Both static methods and stateless instance methods are supported.

The helper's inferred contract uses exclusive lower and upper bounds in
that order. The checker verifies it even for bounds the caller might
never use. A failed induction leaves the result open. This model assumes
sufficient stack space and excludes mutations, shared descendants, cycles
and field reads inside an abstract child subtree.

### Ordered tree updates

For [removing a key](proofs.md#removing-a-key-from-a-binary-search-tree),
use a standalone Boolean spec with a nullable root and an `int` key.
Assume `IsTree` and `StrictlyIncreasingInOrder`. Take a `TreeKeys`
snapshot, call `Remove` on it with the input key, and invoke the method
on the original root and key. Check strict ordering on the returned tree,
then compare the snapshot with its `TreeKeys` using `SetEquals`. Name
the same signed integer field throughout. The snapshot is a proof marker
for a mathematical set.

The verifier supports updates to the current root's key and child links,
direct recursive calls on either child or a previous result, and a loop
following one child field to a minimum or maximum. A call on one child
preserves the other child's links and keys. The extreme key can be read
while its subtree remains unchanged. Recursion assumes
enough stack space. Identity comparisons involving abstract cursors or
recursive results, writes inside child subtrees, helper calls and other
loop bodies remain unsupported. A failed induction is unresolved.

## Arrays and spans

Arrays of numbers can be held in fields of classes and structs (C# and F#). A field read gives
one of the arrays it can hold: an array passed in, one met in another field, one the spec made and
stored, or one not seen before (any length and contents), or null as the field's type allows. Two
fields, or a field and an argument, may hold one array, and a write through one is seen through the
other. Two array arguments may be one array, even in a spec that only reads (`xs != ys` isn't proved)
unless the spec is marked `[SeparateInputs]`. F#'s `Array.zeroCreate` may reuse an empty array.
The prover skips reference comparisons and separation checks when this could matter.

### Array-backed prefix sets

[PrefixSet](proofs.md#prefix-sets) supports an optimized C# class with
a fresh root and nodes containing a Boolean terminal flag and a fixed
array of nullable children. The class and node definitions must be in
the same assembly. Each node constructs its own array of up to 65,536
slots. Use a string `foreach` with the current character minus a constant
as the index. The insertion can use `??=` or a null check and assignment.
Both queries call the same read-only lookup, which returns null on a miss
and the final node otherwise. The checker reads the actual Boolean result
of each wrapper.

Use literal bounds and method names (or `nameof`). The proof assumes
successful allocations and sequential access through the named operations.
It covers duplicate insertions. It does not model deletion, external writes,
empty keys, arbitrary recursive heaps or dictionary-backed nodes. Other
compiled forms can be skipped. A standalone constructor verdict only
checks initialization. Check the history spec's verdict separately.

### Binary grid traversals

The [connected component check](proofs.md#counting-connected-components)
supports a static Boolean C# spec with one `char[][]` parameter. Start with
`Prove.Assume(Prove.BinaryGrid(grid, maxRows, maxColumns))` using positive
integer literals. Query `Prove.Components4` once with `'0'` or `'1'`, then
call an inline integer traversal. The dimension limits must leave room
for worklist capacity doubling and two 32-bit coordinates per entry.
As for other allocations, the model assumes enough memory.

Use an optimized row-major scan with a fresh visited array,
a `Queue<(int, int)>` or `Stack<(int, int)>`, and a local array of the four
cardinal offsets. Use either `new bool[rows, cols]` or
[`new bool[rows * cols]`](../examples/algorithms/NumberOfIslands/Solution.cs).
For flat storage every read and write must use `row * cols + column`.
The dimension limits keep the product in range and the coordinate checks
ensure that each cell has a unique in-bounds index.
The checker recognizes marking a cell and adding it to
the worklist, then draining the worklist with a `foreach` over offsets.
It checks bounds before reads and requires matching coordinates for marks
and insertions. The input stays read-only. Other jagged-array operations,
recursive fills, diagonal connections and different compiled control flow
can be skipped.

The prover checks the traversal before relying on its final count to
refute the caller. A failed or incomplete induction leaves that comparison
unresolved. See the [offset counter example](../tests/csharp/GridComponents.cs).

### Array literals

C# and F# can store an array literal's bytes in the assembly and copy them
into a fresh array with `RuntimeHelpers.InitializeArray`. The prover follows
that copy for fixed-width integers, `bool`, `char`, `float` and `double`.
Each array has its own mutable storage, even when two literals use the same
data field. Later element assignments replace the copied values.

The prover checks the framework call, the local field's layout and the
exact byte count. For compiler-generated storage structs it accepts only
a plain nested type with explicit layout, no fields and no custom attributes.
It skips the copy if the data might change, an instruction
branches into the initializer, or the element type or layout is unsupported.
General field handles and ZeroCore initializers remain unsupported.
See the [C# cases](../tests/conversions/ConstantArrays.cs) and
[F# cases](../tests/fsharp/ArrayPredicates.fs).

### Allocation limits

A fresh array must fit the prover's `Array.MaxLength` limit. On 32-bit .NET the
prover also checks that the payload leaves at least 12 bytes for the object
header, method table pointer and length. This check applies to array creation,
span copies and the minimum backing storage for a list. Input lists and vectors use
the same limits where their storage size is known. Spans over native memory can have more
elements than a managed array.

On 16- and 32-bit targets the prover also checks for overlapping lifetimes of
fresh arrays in a single method invocation. For example, if a method allocates
three 1.5 GiB arrays and then reads all three, the 32-bit check fails. An older
array read after a new allocation must have survived that allocation. A second
reference to the same array adds no storage. A span copy can require the source
and destination at once. In an inlined F# array scan, the prover counts a
predicate's reads only when the scan reaches them. Different iterations of
a sum or fold can read different arrays. For reductions longer than eight
items the prover uses bounds or an invariant. If those allow an overlap
that exceeds the address space, the proof can be inconclusive.

This is a lower bound on simultaneous storage. After branches meet, the
prover keeps allocations common to both paths and remembers which path
used each array. Only a successful, nonempty span copy accesses both
buffers. A span's stored length can be read without its array. The check can miss
arrays retained through other calls, fields or inputs. Proofs still assume
sufficient heap space, including alignment and other allocator overhead.

#### ZeroCore inputs

ZeroCore inputs may have any nonnegative Int32 count that fits the modeled
payload limit. The 32-bit ZeroCore and 16-bit checks count payload bytes alone.
The prover cannot infer a target allocator's count limit from ZeroCore metadata.
It conservatively checks fresh allocations against the host `Array.MaxLength`.
Copying a ZeroCore `byte[]` can therefore report a possible failure on both
32- and 64-bit targets. If callers guarantee that bound, state it as a
precondition. The 16-bit mode also requires reads of managed array lengths
to fit a signed 16-bit integer to avoid sign extension.

Reference arrays use the native pointer size even when the prover represents
each element by its fields. On 16- and 32-bit targets, the prover skips new nonempty
struct arrays when padding or layout makes the physical stride uncertain.
It keeps the element-count limit for such inputs.

### Array predicates and invariants

Numeric arrays and [arrays of records](proofs.md#invoice-lines-as-records) support [element predicates](proofs.md#array-predicates),
[integer and decimal sums](proofs.md#invoice-totals) and
[seeded folds](proofs.md#folds-over-arrays) in C# and F#. Decimal sums
require a proven length of at most eight. For arrays of any length, folds
can prove bounds on numeric accumulators and [state transitions](proofs.md#order-state-machines)
over enum commands.

Object invariants can use an array's length. Reading its elements in an invariant is unsupported
because another reference can change them without calling a method on the owner.

### Aliases and input limits

- A spec that only reads more than 4 arrays takes them as separate (every way they could be one is
  too many to run), and comparing two of them by reference is skipped.
- A call to a `[SeparateInputs]` method must not pass it one array twice (even an empty one), nor a
  span over an array next to an argument that may hold it.
- At most 4 arrays of each element type are met in fields; a spec that reaches more fails ("reaches
  more int[] arrays").
- A span argument may be over an array a field holds: with a span argument, a spec that writes memory
  and reads an array field is skipped unless it is marked `[SeparateInputs]`.
- If the prover replays a constructor to learn a `readonly` field and the constructor reads an
  array field, the prover leaves the value unconstrained. This can produce false failures.

### Records in array slots

- One-dimensional arrays can contain flat structs or sealed classes derived directly
  from `object`, including C# and F# records. Use scalar fields such as integers,
  enums, booleans or decimals. The prover supports field reads and simple getters.
  [Nullable annotations](specs.md#nullable-annotations) apply separately to
  the array and its elements. Fresh reference arrays start with null slots.
  Without element annotations, an input slot may also be null.
- You can replace an array slot and copy struct values. Reference elements are
  represented by their field values and a null flag. The prover skips identity
  comparisons, writes that could change a stored object's fields through an alias,
  and calls or loops that could invalidate these values.
- A field can hold a record array. Two fields, or a field and an array parameter,
  can refer to the same array. For an array reached through a field on an input
  object, check for null reference elements even if the field declares `Line[]`.
- Arrays of strings, nested records and classes with object invariants are
  unsupported. Record arrays have a logical layout. Raw byte access, span
  views and replay of record array inputs are unsupported.

### Span operations

Spans of numbers are modelled with their members as .NET defines them: the indexer, `Length`,
`Slice` and ranges, `Span<T>.Empty`, `new Span<T>(array[, start, length])`, `AsSpan` (of arrays and
strings), `Fill`, `Clear`, `CopyTo`/`TryCopyTo` (as memmove), `ToArray`, `Reverse`, `SequenceEqual`,
`StartsWith`, `IndexOf` and `Contains` (integers and chars), and `Array.Copy` of arrays of one element
type. Each throw .NET has (a range past the end, a destination too short, null) is reported.

- On ZeroCore, supply the SDK's `BflatLib.dll` with `--ref` for numeric array
  `AsSpan` calls. The prover follows the library code to the span constructor.
- `SequenceEqual`/`StartsWith` compare element by element when a length is known and at most 64;
  otherwise equal spans are known to have equal lengths and unequal ones to differ somewhere.
- `IndexOf` of a span whose length isn't a known constant of at most 64 is -1 or an index holding the
  value: not that it is the first, nor that -1 means none holds it (false failures only).
- `ToArray` reports spans that may exceed `Array.MaxLength`. It can reuse an empty array.
  Reference comparisons and separation checks that depend on
  the identity of a possibly shared empty array are skipped.
- `stackalloc` isn't modelled (#2).

## Lists

Seeded folds over arrays and lists can carry a [record accumulator](proofs.md#record-accumulators).
The prover checks field bounds and whether two initially zero counters of the
same width add up to the number of items processed. An accumulator can also
be a CLR enum or contain one. For [order state machines](proofs.md#order-state-machines),
the prover can relate an enum state to a Boolean field tracking a past event.
Unnamed enum values remain possible unless the proof rules them out.

### Queue and stack ownership

Use the experimental [queue and stack check](how-to/own-queue-items.md)
for moves, peeks, removal, direct tests of `TryPop` and `TryDequeue`,
iteration and primitive snapshots. The checker recognizes empty and capacity
constructors. An arbitrary enumerable may contain duplicate references.
For functional stacks and two-list queues, see
[borrowing from F# collections](how-to/borrow-fsharp-collections.md).

### Zero collection ownership

Supply the matching executable Zero libraries with `--corelib System.Private.CoreLib.dll`
and `--ref BflatLib.dll`. The ownership check recognizes primitive array
`AsSpan` overloads and `CollectionsMarshal.AsSpan` on primitive lists.
It assumes the Zero collections with a saved `CollectionHome` use that home
for backing storage. Growing an outer `List<T>` inside an object scope is
safe under this assumption. A reference allocated in that scope can enter a
local queue only when the queue is known to have the same lifetime.
Removing the reference preserves its scope.

Copies of a primitive `ArenaList<T>` share one header. Mark a by-value
input `[BorrowedMut]` or `[Owned]` for writable access. A `[Borrowed]`
input can supply a view converted immediately to `ReadOnlySpan<T>`.
The checker tracks `Create`, direct `AsSpan`, `Count`, `Capacity`,
`IsCreated`, `Get`, `Set`, `Add`, `RemoveAt` and `Clear`. It conservatively
ends a view on a possible mutation through any copy. Use simple argument
loads for these instance calls. The check assumes a live backing arena.
Raw pointers, arena resets and arbitrary unmanaged element types remain
outside this model.

An `ArenaList<T>.Add` can replace the buffer in the shared header. Closing
an object scope on the same arena can free the replacement. Inside a scope
the checker accepts `Add` only when every path creates the list in that scope.
It can flag a safe append when capacity is sufficient, the arenas are
distinct or the list's origin is unknown inside a helper. Operations such as
`Set` that keep the buffer can still use an outer handle.

Run `python3 tests/zero-ownership/check.py path/to/DotNetProve.dll path/to/zero-libraries`
with the .NET 11 SDK to check both widths against real Zero assemblies.

### Numeric lists

For stale views after a list edit, use the experimental
[list ownership check](how-to/borrow-lists.md). It tracks
`CollectionsMarshal.AsSpan` on primitive lists. The value proofs below
still skip that operation.

For `List<T>` (F# `ResizeArray`) with numeric elements up to 64 bits, the prover supports
empty and capacity constructors, collection initializers, `Count`, indexing, `Add`, `Insert`,
`RemoveAt`, `Clear` and `ToArray`. Two references can point to the same list. A write through
either reference changes what both observe and must respect `Prove.Modifies`.

- The prover follows `Count` and indexed reads through local
  `IReadOnlyCollection<T>` and `IReadOnlyList<T>` views of whole numeric
  arrays or exact numeric lists, including `char`. It also handles the
  `ReadOnlyCollection<T>` returned by `List<T>.AsReadOnly()`. Construct
  the list locally or establish its exact type as below. Reads use the
  current contents and bounds. For an array, an invalid index through
  `IReadOnlyList<T>` throws `ArgumentOutOfRangeException`. Direct array
  indexing throws `IndexOutOfRangeException`. See the
  [view examples](../tests/immutability/Frames.cs).

#### Capacity and growth

- Capacity and count must fit in `Array.MaxLength`. Before `Add` or `Insert` on an input
  list, use a guard or a precondition that leaves room for another element.
- On 32-bit .NET an input list may be full. The prover checks whether its
  current buffer and the new buffer can coexist during growth. For a full
  nonempty list, .NET doubles capacity up to `Array.MaxLength`. For example,
  a list of 402,653,184 integers can need 1.5 GiB plus 3 GiB while copying.
  The model does not track spare capacity, so it can warn when a particular
  list already has room. Locally created lists retain the minimum-size check.

#### Aggregation and search

- [Seeded LINQ `Aggregate`](proofs.md#folds-over-lists) supports integral or enum
  elements and a read-only folder. For `Aggregate`, `All` and `Any`, use a list
  constructed locally or establish its exact type with a runtime check such as
  `xs.GetType() == typeof(List<int>)` on a non-null list. A subclass can change
  the enumeration, so unguarded calls on list parameters are skipped.
- `Contains` and `IndexOf` support integral elements. The search is exact for a known
  count of at most 64. Otherwise a reported index must hold the element, but the
  prover may miss a match or report a later one.

#### Sharing and invariants

- An input list may share its backing array with a shallow copy or with an array retained
  by a custom collection during construction. The prover skips element accesses when
  other list or array inputs or fields of the same element width could share that storage.
  It also skips writes when a span input could view list storage, even through a union.
- The prover skips list reads in object invariants because an alias can change the
  list. It also skips `foreach`, other interface calls, `Capacity`, `Sort`, `CollectionsMarshal`
  and classes derived from `List<T>`.

### Lists of strings

For a locally constructed `List<string>`, the prover supports empty and capacity
constructors, `Count`, indexing, `Add`, `Clear` and `ToArray`. An alias sees changes
to the list. A snapshot has its own storage. The framework `Count` getter can be
used in a loop invariant for both numeric and string lists. String list inputs
and fields are skipped.

## F# functions and computation expressions

A [custom computation expression](how-to/check-computation-expressions.md)
can use ordinary F# builder methods without `inline`. The prover runs the
compiled builder and follows calls to known F# closures. The builder
decides whether to invoke the continuation, how often and with which
arguments. A closure can capture values, including references to mutable
objects. Changes to those objects are visible to the caller.

When F# lowers a captured `let mutable` to a local `FSharpRef` cell, the
closure and its caller share the cell. The prover models construction and
`get_contents` and `set_contents` for integral values up to 64 bits,
Booleans, supported enums and sealed F# reference records. The cell
allocation counts for `NoAlloc`. A cell supplied as a spec input is
unsupported. Compare [`captureAlias`, `staleCapture` and `writeInClosure`](../tests/immutability-fsharp/Bindings.fs).

### Closures and builders

- Supported call shapes include single-argument functions, `unit -> 'T`
  thunks and optimized functions with two through five arguments.
  A branch can select a closure locally or return it from a helper.
  Each path keeps its own captured values, even when both closures use
  the same generated method. See the [higher-order examples](../tests/functions-fsharp/HigherOrder.fs).
  The compiler must supply a concrete closure with a matching `Invoke`
  body. A spec cannot quantify over arbitrary functions.
- [Function composition and partial application](../tests/functions-fsharp/Pipelines.fs)
  support `f >> g` and `g << f` with known callbacks. Applying an optimized
  binary function to its first argument captures that argument and delays
  the body until the second argument arrives. Creating the partial
  application can allocate.
- The [tested builders](../tests/functions-fsharp/Specs.fs) use `let!`,
  `return`, `return!`, `Delay` and `Run`. A builder can also delegate
  `Bind` to `Result.bind` or `Option.bind`. Only `Ok` and `Some` call the
  continuation. The normal limits on compiled methods still apply,
  including those on asynchronous workflows and exception handling.
- If a captured callback returns only `Ok`, F# can generalize its error
  type and emit an unsupported `FSharpTypeFunc`. Give the callback a
  concrete return type, for example `let next x : Result<bool,string> = Ok (x > 0)`.
- A module-level builder can be a fieldless class with an empty constructor
  if the file initializer is also supported. If startup code prevents a
  check, try a local builder instance when that preserves the behavior.
- A callback passed to a method that the prover replaces with a contract
  summary is unsupported. The prover needs the method body to follow
  what happens to captured state.

## F# lists, options and results

An immutable list input has a symbolic length and an element at each index.
For lists of integral values, structural equality checks equal lengths and equal
values at every valid index. This covers all input lengths representable
by a nonnegative `Int32`, without choosing an unrolling limit.

```fsharp
[<Prove>]
let reverseTwice (xs: int list) =
    List.rev (List.rev xs) = xs

[<Prove>]
let filteredPositive (xs: int list) =
    xs |> List.filter (fun x -> x > 0) |> List.forall (fun x -> x > 0)
```

### List element types

- List inputs support integral elements through 64 bits, enums, chars and bools.
  Use `[]`, `::`, `@`, pattern matching, length, emptiness, indexing, head, tail,
  `List.tryHead` and `List.rev`. Guard partial operations. When adding elements,
  ensure the resulting length fits in `Int32`.
- For a list of supported F# reference records, a read at a valid index
  yields a reference to the record at that position. This works for list
  inputs and list fields of F# reference records, including
  [mutable records](#mutable-records-in-lists). For example,
  [`historyAt`](../tests/immutability-fsharp/Frames.fs) proves that a copy
  retains the same address and city at any valid index, even after a helper
  updates a ledger. List fields also support the integral elements above.

#### Shared records

- Different positions can hold the same record. An element can also be a
  separate argument or, for `(Rate | null) list`, null. In a counterexample,
  `rates[0] = rate` means the first element is the argument named `rate`.
  The [object limit](#following-object-references) applies to records
  followed during the proof. It does not bound the input list length.
- For lists of records, compare the fields you need at an arbitrary valid
  index or use [`List.forall` and `List.exists`](#checking-record-list-predicates).
  To return the first matching record, use
  [`List.tryFind` or `List.find`](#finding-the-first-record).
  Whole-list structural equality remains unsupported.
  For other immutable payloads such as
  nested lists, a record field can still supply its length and emptiness.
- F# list inputs also support decimals, two-case reference unions with one
  decimal per case, and immutable reference records with a list field
  alongside scalar or string fields. Each list field can contain integral values, decimals or those
  unions. A static F# proof can also take such a record with a list field
  directly, along with a union value of the list's element type.
  Use non-null records, lists and cases. Read the fields and match
  the cases explicitly. This model compares field values. It does not track
  the identities of records containing these nested lists. See [filtering records by a total](proofs.md#filtering-records-by-a-total).

### Comparing time values

The [radio checks](../tests/radio/Radio.fs) use `DateTimeOffset`,
`DateTime` and `TimeSpan` as scalar inputs, record fields, option payloads
and workflow data. Equality and ordering use UTC ticks for
`DateTimeOffset`, clock ticks for `DateTime` and signed ticks for
`TimeSpan`. The date range is zero through 3155378975999999999 ticks.
All signed 64-bit durations are allowed. Compare the values directly
or read `UtcTicks` for instants and `Ticks` for dates and durations.
The model omits offsets and `Kind`. Operations that need them, time zone
conversions, time constructors and clock reads fall outside this model.
The prover rejects raw reinterpretation such as `Unsafe.As<DateTime, long>`.
The logical tick value describes comparisons and cannot represent the
physical layout. Allocation checks count 16 bytes for each inline
`DateTimeOffset` in a list or supported struct array. For a list created
with an explicit capacity, the prover counts at least that much backing
storage while the list remains live, including during `ToArray()`.
Dates read from
array fields, lists, maps and dictionaries have the same range as
ordinary date arguments.

### Opaque deterministic helpers

Some helpers are too complex to prove, such as a hash or a rate lookup. A
spec may only need the helper to give the same answer each time. Mark it
with `[<OpaqueDeterministic>]` and the prover skips its body.

```csharp
static class Shipping
{
    [OpaqueDeterministic]
    static int Fee(int grams, string service) => HashCode.Combine(grams, service);

    [Prove]
    static bool SameFee(int grams, string service) => Fee(grams, service) == Fee(grams, service);

    [Prove]
    static bool IgnoresWeight(int first, int second) => Fee(first, "air") == Fee(second, "air");
}
```

```text
ok   SameFee (nint 64): proved (conditional on pure, total, deterministic Shipping::Fee(Int32,String)Int32)
```

`SameFee` holds because both calls have equal arguments. `IgnoresWeight`
fails, since different weights may give different fees. Nothing else is
known about a result, so a claim such as `Fee(grams, service) >= 0` fails too.
To state facts about the result, write a
[trusted contract](specs.md#trusting-a-contract-for-outside-code).

Use it on a static, non-generic helper without contracts in a `Prove` or
`StateMachine` spec. It can take one or more arguments. Each argument and
the result must be a string, `bool`, `char`, integer or enum. Strings
compare by their text. Other values compare after conversion to the
parameter's type. The C# spelling is `[OpaqueDeterministic]`. In F# open
`System.Runtime.CompilerServices` and use
`[<OpaqueDeterministic; MethodImpl(MethodImplOptions.NoInlining)>]` on the
helper. Release optimization can erase the call and its marker. See
[titleFingerprint and sameTitle](../tests/radio/Radio.fs).

The prover intentionally matches `OpaqueDeterministicAttribute` by short
type name. An internal attribute in `namespace global` with a parameterless
constructor works. Run `dotnet prove annotations fsharp` or
`dotnet prove annotations csharp` for the matching declarations.
Temporary specs receive them automatically. The target project stays unchanged.

To leave the implementation alone, use
`[<Prove; OpaqueDeterministic("Rotation::fingerprint")>]` on a Boolean
spec or `[Prove, OpaqueDeterministic("Rotation::fingerprint")]` in C#.
The CLI option `--opaque Rotation::fingerprint` and MCP argument
`"opaque": ["Rotation::fingerprint"]` apply across the proof run. Use
the exact compiled type and method name. If several overloads qualify, give the
full signature that the error lists, such as `Shipping::Fee(Int32,String)Int32`.
A `string -> string` overload is chosen without one.
Run-wide overrides apply at call sites. If the helper has its own check
such as `[NoThrow]`, the prover checks its implementation independently.

Named overrides normally require a surviving call too. For the exact
[F# fingerprint example](../tests/radio/Rotation.fs) the prover also
recognizes an inlined sequence of `Encoding.UTF8.GetBytes(string)`,
`SHA256.HashData(byte[])` and `Convert.ToHexString(byte[])` when that
sequence is the entire helper body. This covers **all identical sequences**
in the same module that load the input from an argument or local. The
compiled code cannot identify which copies originated in that helper.
Use this only if the assumption holds at every such site. For instance,
`GetBytes` throws on null. The rotation example maps a missing title to
empty text before calling `fingerprint`. The separate
[`nonNullTitle` check](../tests/radio/RotationChecks.fs) verifies that input
without the opaque assumption. When the solver establishes that
`Prove.Assume` makes the call unreachable, it can check that path without
any assumption about the helper.

The caller assumes that the helper is pure and returns normally on every
input it receives, including null when allowed. Equal arguments imply
equal results. String results can be null and different inputs can have equal
results. No reference identity, output format or uniqueness is guaranteed.
The prover skips the helper body at the call and names the assumption in
the caller's report. A successful proof is `conditional`. Counterexamples
also depend on the assumption. Reports include helpers used indirectly
through a callee's contract. Discovery withholds a stronger precondition
when checking a caller requires this assumption. The prover rejects
`[MustThrow]` on an opaque helper because the model assumes normal return.
The `uniqueFingerprints` negative test checks the
limits of this model and gives no evidence about the real hash function.
Use `[Deterministic]` to request a separate check of supported code.

For `Reachable`, a conditional witness requires the goal to hold for
the same commands across all allowed deterministic interpretations.
The prover fixes the command cases, direct inputs and reuse of F# `Choice`
instances, leaving unprinted data free. A displayed state is an example.
If a candidate requires a particular output, the prover tries alternative
inputs at the same depth and searches longer histories through six commands.
It checks safety independently of these bounded retries. Without
a confirmed witness or a concrete failure, the result stays unresolved.
Inference suppresses verified suggestions
that depend on opaque helpers. Contract mutation treats those baselines
as inconclusive, including dependencies checked through other contracts.

Different workflow steps must agree on the output for a given input.
When finite graph exploration finds a possible failure involving an
opaque helper, the prover rechecks it from the initial state with one
interpretation of the helper across the history. If induction remains
inconclusive and no consistent failure appears within six commands,
the result is `skipped`. See the [workflow regressions](../tests/workflow-soundness/csharp/Rules.cs).

### F# active patterns and Choice

Partial patterns can return a Boolean or an option, including when
parameterised by a catalog. The [radio example](../tests/radio/Radio.fs)
matches `MissedSlot catalog.LastAired` and `OnFile catalog prior`.
The prover follows the generated calls and branches. Each operation
inside the pattern must be supported.

Match a complete active pattern in a Boolean spec and check each case
against the original input. For example, the remainder of a negative odd
integer can be `-1`. Checking its low bit gives an independent parity test.

```fsharp
let (|Even|Odd|) (n: int) =
    if n % 2 = 0 then Even else Odd

[<Prove>]
let parity (n: int) =
    match n with
    | Even -> n &&& 1 = 0
    | Odd -> n &&& 1 = 1
```

Changing the test in the pattern to `n % 2 = 1` sends zero to `Odd` and
breaks the spec. Single-case and partial patterns use the ordinary rules
for their compiled results, including `option`, `voption` and `bool`.

Complete patterns with two through seven cases return F# `Choice` values.
Arguments and local choices can carry another choice, an F# record,
`unit`, integers up to 64 bits, enums, characters, booleans or strings.
Only the selected case contributes to structural equality. For example,
`v.Choice1Of2.Choice2Of2 = 42` identifies both matches and the value that
breaks the spec. A null choice differs from a case holding null.

Use `=` to compare contents and `obj.ReferenceEquals` or
`LanguagePrimitives.PhysicalEquality` to check sharing. Two inputs may
refer to the same choice. Each construction allocates a distinct wrapper
and counts toward `NoAlloc`. Two wrappers can still share a mutable record,
so a write through one can affect a read through the other.

On a normal contracted return, the selected payload must satisfy its
nullability annotation at each nesting level. A nullable outer choice
can be null, but a present case still owes its payload guarantee.

When replaying an identity check, reuse the same instance for matching
labels. Two strings shown as `"test" (4 chars) #1` and `"test" (4 chars) #2`
need separate instances, even though their text matches. In a command
history, two occurrences of `Choice1Of2(32)#1` share that inner choice.
The enclosing commands can still be distinct.

Structural comparison supports ordinary reference and struct records with
integral or string fields. Records marked `[<ReferenceEquality>]` compare by
identity. When a record comes from an array, the model retains its fields
but lacks its identity, so reference equality remains unresolved.
Custom equality, ambiguous payload types and choices stored in
record fields remain unresolved. The pattern body must itself be supported.
See the [active pattern tests](../tests/fsharp/ActivePatterns.fs) and the
[state machine examples](proofs.md#guards-and-data-carrying-states).

### Options and results in fields

- `option`, `voption` and `Result` support integral payloads and strings.
  Constructors, pattern matching and structural equality retain the case and
  payload. Reading the value of `None` or `ValueNone` fails a proof.
- `obj.ReferenceEquals` on F# `option` compares the option objects themselves.
  Copying a field preserves its identity. Constructing a second `Some song`
  creates a distinct option even when both hold the same song. Two `None`
  values are both null. The [radio workflow](../tests/radio/Radio.fs)
  checks this when the queued song moves to the current slot.
- These cases can also appear in fields of reference records and classes.
  Arguments and fields can carry a sealed reference type, including the
  containing F# record. Both arms of a `Result` can carry records. Pattern
  match and compare the relevant fields explicitly. Structural equality
  of record payloads and nested wrappers such as `Result<Employee option, string>`
  are unsupported. With nullable checking, `Some null` in an
  `(Employee | null) option` is distinct from `None`.
  When a parameter wraps an object with an invariant, the active case
  supplies that invariant on entry. A writer must preserve it on return.
  For example, a method taking `Result<Meter, string>` must leave the
  original meter valid on the `Ok` path, even if the method returns an error.
  [Check a manager assignment](how-to/check-managers.md) shows how to
  compare employee IDs. A direct reference can point back to the employee.
  Following a chain can exhaust the prover's [object pool](#following-object-references). A report that
  more objects are needed leaves the claim open.

### Predicates, maps and folds

- [Automatic callback purity inference](specs.md#automatic-purity-inference-for-f-callbacks)
  follows named F# helpers, closed instance methods and known function
  arguments. It accepts local assignments, forward branches, arithmetic
  and reads of fields or supported F# reference cells. Generic comparison
  helpers can be specialized at `int`. The analysis requires an available
  body and rejects recursive cycles, open dispatch and unrecognized
  effects. Each invocation still runs the usual safety checks.
- `List.forall`, `List.exists` and LINQ `All` and `Any` on integral arrays and
  `List<T>` use quantified checks. Use pure predicates. The checks stop at the
  first decisive element. Filters visit every element. For optimized F# loops,
  the prover recognizes simple comparisons on the head followed by a step to
  the tail with the other arguments unchanged. A helper may receive a
  captured predicate. For integral F# lists, `List.tryFind` returns the
  earliest retained match or `None`. See also [record searches](#finding-the-first-record).
- A [filter, map and fold pipeline](proofs.md#checking-a-list-pipeline)
  can use composed, read-only callbacks. A map over a filtered scalar list
  preserves the selection and checks every retained element. For lists of
  non-null reference records with only `int` fields, a read-only map to
  `int` can feed a fold. A record mapper that generates a safety obligation
  leaves this check unresolved. A later quantified scan of the projected
  heap records can also be unsupported.
- [`List.map` and `List.forall2`](proofs.md#comparing-a-list-before-and-after-a-map)
  support position-by-position checks on unfiltered F# lists at any
  supported length. A read-only map can use arithmetic, immutable record
  copies and nested updates to decimal union cases. The prover checks the
  entire map, including exceptions. A pair predicate stops at the first
  false pair and can encounter a length mismatch. Use simple inline
  predicates with optimized F# builds. Unrecognized compiler loops,
  callbacks with writes and nested pair predicates can be skipped.
- [List.fold and List.foldBack](proofs.md#folds-over-lists) accept an explicit
  seed and a known folder. The same rules apply to `Array.fold` and
  `Array.foldBack`. A helper can take the folder as a parameter or capture
  a predicate that the folder calls. For induction each callback must be
  read-only. Some compiler-generated adapters remain unsupported.
  A filtered list can feed a map, a fold, another filter, a predicate or a reversal.
  Appending filtered lists requires their combined source lengths to fit
  in `Int32`. A filtered singleton supports `List.isEmpty`. General filtered
  lengths and indexing are unsupported. [Replay](cli.md#f-list-counterexamples)
  can reconstruct complete short F# lists including records with nested
  decimal unions. Other non-null functional inputs remain unsupported.

### Filtering and induction

- [Prove.IsFilterOf](proofs.md#checking-an-exact-filter) checks the complete
  F# result, including order and duplicates.
  [Prove.IsSubsequenceOf](proofs.md#raising-a-filter-cutoff) allows extra
  elements while preserving the order and multiplicity of required values.
  Use pure predicates and standard structural equality. Filters of the same
  input support every length when equal values give the same decisions.
  Separate lists and predicates testing string identity require underlying
  lengths of at most eight and supported element comparisons. Custom equality,
  reference equality on records and floating-point fields are unsupported.
- An optimized nested `List.forall` can bound the decimal amounts in a
  record's list field. For the [income filter](proofs.md#filtering-records-by-a-total),
  a safe per-item bound lets the prover check optimized `List.sumBy` and
  additive `List.fold` loops with a zero seed at every list length. It
  can infer nonnegativity and bounds proportional to the length from
  whole-number limits. Prepending one safe nonnegative amount to a record's
  list preserves or increases its total if the new length fits in `Int32`.
  Up to eight items can be evaluated exactly. Other nested collection
  predicates are unsupported.
- [List induction](proofs.md#f-list-induction) supports recursive contracts,
  including list-valued results. A single list can supply the termination measure.

See the [F# cases](../tests/fsharp/Functional.fs) and [LINQ cases](../tests/csharp/Quantifiers.cs).

### Mutable records in lists

An F# list fixes which reference each position holds. You can still
change a mutable field through that reference. For example, after
`accounts.[i].Balance <- 7`, the balance at `j` is also 7 whenever
`obj.ReferenceEquals(accounts.[i], accounts.[j])` holds. The indices can
be different. In [`positionsAlias`](../tests/immutability-fsharp/MutableLists.fs),
the counterexample shows `accounts[1] = Account#1` and
`accounts[0] = Account#1`.

The same account can appear in two lists or as a separate argument.
[`listUpdate` and `otherList`](../tests/immutability-fsharp/MutableLists.fs)
check arbitrary valid indices. The prover follows only the references
the proof reads. The list length can be symbolic and the 64-element
limit for ordered callbacks does not apply to these reads and writes.

For a contracted helper, the prover can follow a returned element or
a scalar write through the head, a constant index or an integer argument.
In [`listFrame`](../tests/immutability-fsharp/MutableLists.fs), the caller
knows that `postAt` keeps the tag unchanged even though the contract only
specifies the new balance. A computed index such as `accounts.Length - 1`
can force the caller to forget which fields were preserved. The helper's
own proof still checks the access and its bounds.

Mutable elements must be sealed, non-generic F# reference records with
supported fields and no object invariant. The input support does not
extend to arbitrary list-valued contract results containing mutable
records. Handle empty lists and nullable elements explicitly.

When a contracted helper expects a list of non-null records, the caller
must establish that every element is non-null. The same check applies
when storing a list in a field with that element type. In
[`nullTail`](../tests/immutability-fsharp/ListBoundaries.fs), the helper
reads only the head, but the second element violates its input assumption.
Use `(Leaf | null) list` when null elements are valid.

A contract can specify the length of a returned list without describing
the identities of its elements. In
[`wrappedLength` and `sharedChild`](../tests/immutability-fsharp/ListBoundaries.fs),
the caller proves the length is one. The prover skips reading a record
with nested object references from that symbolic result. A fresh wrapper
can still hold the very child the caller passed in.

### References in list callbacks

For a list with a known length of up to 64, the prover runs the compiled
F# callback once per element in order. The values and their identities can
still be symbolic. In [`mappedCopies`](../tests/immutability-fsharp/ListOwnership.fs),
`[a; a] |> List.map freshAccount` produces two independent accounts.
With `List.map id`, both positions still refer to `a`. Writing through the
first result changes what the second one sees.

`List.filter` remembers which elements passed when the predicate ran.
Changing an account's tag later can change the value you read through
a retained reference. It cannot remove that account from the result.
The prover can check the filtered length, index the result and run
another map or filter on the retained elements. In
[`guardedMap`](../tests/immutability-fsharp/ListOwnership.fs), filtering
out a zero tag prevents both a division by zero and a write to that account.

For arbitrary input lengths, the prover recognizes a compiled map
callback that simply returns its argument or a captured sealed object.
In [`capturedAt`](../tests/immutability-fsharp/ListOwnership.fs), every
valid index names the same account. This shortcut excludes callbacks
with writes or additional operations. Other maps need a known list
length within the limit. The prover never truncates a longer list.
For integral lists of arbitrary length, a supported read-only filter
uses a quantified predicate. Its result cannot be indexed or measured.

### Filtering lists of records

The prover can check `List.filter` at any input length for a list
parameter or an F# reference record field such as `portfolio.Accounts`.
The elements must be non-null F# records. You can check `Length`, guard
`Head` with `IsEmpty`, read a valid index or filter the result again.
The result keeps the original order, including repeated references.

In [`filterAgain`](../tests/immutability-fsharp/RecordFilters.fs),
`List.filter (fun x -> x.Tag > 0) accounts` runs before the only account's
tag is set to zero. If its original tag was positive, the first result
still contains that account and reading its tag yields zero. Running the
same filter again gives an empty list.

A `let` binding keeps the list it read, even if a mutable field later
holds a different list. In [`portfolioBranch`](../tests/immutability-fsharp/FieldFilters.fs),
the original account has a positive tag and its replacement has a zero
tag. Filtering the field for positive tags gives an empty list exactly
when the caller replaces the field. The saved list still holds the
original account.

You can assign an input list, another tracked field, a supported filter
result or `[]` to the field. In [`savedFilter`](../tests/immutability-fsharp/FieldFilters.fs),
writing the result back to the field keeps the first matching account.
Changing that account through an earlier reference affects the next
filter. If a call can replace the list with an unknown value, the prover
can skip the filter.

Use a direct Boolean field or a comparison of a 32-bit integer field
with a constant or captured threshold. A captured Boolean can also
select all or none of the input. The prover checks the compiled callback.
This support excludes nullable elements, writes, calls and arithmetic
that could throw.

The prover counts matches up to each position the proof reads. It bounds
the number of matches between those positions by the size of the gap.
This can produce a counterexample that depends on unexamined elements.
Replay such a case with a concrete list before treating it as a bug.

### Checking record list predicates

Use `List.forall` to check every record or `List.exists` to look for a
match. Both work on arbitrary-length F# list parameters, record fields
and [filtered lists](#filtering-lists-of-records). On an empty list
`List.forall` returns true and `List.exists` returns false.

In [`recordAllAt`](../tests/immutability-fsharp/RecordQuantifiers.fs),
`List.forall (fun x -> x.Tag >= minimum) accounts` establishes the bound
for any valid index. Conversely, reading one account above the threshold
is enough to prove `List.exists (fun x -> x.Tag > minimum) accounts`.
Filtering with the same test yields a nonempty list exactly when
`List.exists` returns true.

A saved Boolean describes the fields when the scan ran. In
[`recordAllBeforeWrite`](../tests/immutability-fsharp/RecordQuantifiers.fs),
the original result still describes the old tag after a write sets it
to zero. A new scan sees zero and rejects the list. For a failing check,
`accounts[0].Tag at scan = 0` identifies the field value the predicate saw.

Use non-null record elements and a direct Boolean field or simple
comparisons of 32-bit integer fields, constants and captured values.
The prover recognizes both direct F# calls and the compiler's optimized
loop over the head and tail. Predicates that write or can throw are
outside this model. The prover checks a matching position for a true
`List.exists` and a violating position for a false `List.forall`.
The [object limit](#following-object-references) still applies to
records followed in the proof.

### Finding the first record

`List.tryFind` returns `Some` with the first matching reference or
`None` if there is no match. `List.find` returns the same reference
and throws `KeyNotFoundException` if nothing matches. Use
[`List.exists` with the same predicate](../tests/immutability-fsharp/RecordFind.fs)
to establish that a match exists, provided the list and relevant fields
stay unchanged until the search.

In [`findAgain`](../tests/immutability-fsharp/RecordFind.fs), both entries
start with a tag of 1. The first search selects the head. After the caller
sets its tag to zero, the saved reference sees zero. A new search for a
tag of 1 selects the second account if it is distinct. If both positions
refer to the same account, the new search returns `None`.

The [same predicate restrictions](#checking-record-list-predicates) apply
to searches over arbitrary-length inputs, record fields and filtered
lists. For literals and locally constructed lists with up to 64 known
positions, the prover checks candidates in order. Ignoring the result of
`List.find` still leaves the exception to handle. A caller can catch
`KeyNotFoundException`, allow it with `Throws`, or use `MustThrow` to
[check that a search always fails](../tests/immutability-fsharp/ListBoundaries.fs).

## Strings

Strings are values that never change: inputs, fields, literals, `string.Empty`, `Length`, the indexer,
`==`/`!=`/`Equals` (ordinal, as .NET's are), `string.IsNullOrEmpty`, `Concat` (`+` of two to four),
`Substring`, `IndexOf(char)`, `IndexOf(char, int)` and F#'s `String.length`.

- Character search returns the first matching UTF-16 code unit at or after the start,
  or −1 if there is none. A start equal to the length is valid. A negative start or
  one beyond the end throws. Search inside a quantified predicate is skipped.
- Fresh `string[]` arrays support length, reads and writes. A list or array stores
  string references like a string field, including nulls and duplicates. For array
  inputs and results from contracted calls, the prover tracks nullness and length
  only. It skips element access through those references, array identity comparisons
  and conversions to other array types.
- `Contract.ForAll` and `Contract.Exists` can read elements of fresh string arrays
  and local string lists at the bound index. They can test for null, compare text
  and read lengths and characters. A variable-length substring or concatenation
  stored in one of these collections retains its characters. See the
  [string sequence tests](../tests/csharp/StringSequences.cs).

### Comparing text

- Two strings compare char by char when one has a known length of at most 64 (a literal, say).
- Otherwise two whole strings (inputs, fields, literals, contracted results, a made string once
  stored) are equal exactly when their texts are: equal ones have the same length and chars,
  equality is symmetric and transitive, and unequal ones differ somewhere. Two strings made by `+`
  or `Substring` that were never stored compare only by length, so a spec that needs more about them
  fails rather than proves.

### Substrings and concatenation

- `Substring` and `Concat` give a new string, but where the code shows the result is the whole
  string (`s.Substring(0)`) or empty: then .NET's (`s` itself, or `""`), as .NET does. `s.Substring(k)`
  with `k` 0 at run time is a new string here, though .NET returns `s` (false failures only).
- A made string stored in a field keeps its length, and its text only when its length is a known
  constant of at most 64 (one made of literals, not `s + "!"`).
- A made string that meets a string of other memory where two paths join (`c ? a + b : "x"`) can't be
  used after it (skipped); one that meets another made string of the same memory is a new string
  when stored (not either of the two). Inside quantified predicates, joining two
  strings is skipped. Comparing two whole stored strings selected by a predicate
  index checks length and contents. This can require a nested quantifier over
  the bytes of each pair.

### Literals and length limits

- Literals with one text are one string, and `""` is `string.Empty`: CoreCLR and NativeAOT intern
  literals, though ECMA doesn't promise it (`CompilationRelaxations.NoStringInterning`).
- A literal longer than 256 chars is known by its first 256 when compared with or joined to a string
  of unknown length (its text past them is any: false failures only).
- A string is at most .NET's longest (0x3FFFFFDF chars). A `+` that may go past it fails
  (`makes a string longer than .NET allows`), as `new T[n]` with `n` too big does: bound the lengths
  with a Requires or `Prove.Assume`.
- Other members of `String` (`StartsWith`, `IndexOf`, `Format`, interpolation) are skipped.

## Floating point and decimal

`float`, `double` and `System.Half` inputs include subnormals, both signs of zero, infinities and
`NaN`. The prover uses Z3's IEEE floating-point operations for arithmetic and comparisons.
`Half` arithmetic runs in `float` and rounds back to `Half`. Division by zero can produce infinity
or `NaN`. You can use `IsFinite`, `IsInfinity` and `IsNaN` in assumptions and contracts.

```csharp
[Prove]
static bool Ordered(float x, float y)
    => (x < y || x >= y) == !(float.IsNaN(x) || float.IsNaN(y));

[ProveFails("returns false")]
static bool FloatRounding(float x)
{
    Prove.Assume(x == 16777216f);
    return x + 1 > x;
}
```

`decimal` uses a 96-bit coefficient and a scale from 0 to 28. The prover checks `+`, `-`, `*`,
`/`, `%`, comparisons, integer conversions and rounding to even. Overflow and division by zero
fail a proof. Values such as `1m` and `1.00m` compare equal.

The prover skips operations that inspect the decimal encoding (including `GetBits` and `Scale`),
conversions between decimal and binary floating point, and unchecked floating-point casts to
integers smaller than 32 bits. Arithmetic can produce a quiet NaN with any sign and payload,
so properties that depend on those bits can fail. See the [C#](../tests/csharp/Numbers.cs) and
[F#](../tests/fsharp/Numbers.fs) specs for more examples.

## Dictionaries, maps and sets

F# `Map<string,string>` works as an argument and as an immutable record
field in a Boolean spec or workflow state. Use `Map.tryFind`,
`Map.containsKey`, `Add` and a guarded indexer. String keys compare by
content. In the [radio example](../tests/radio/Radio.fs), `mapCopy`
checks replacement and preservation at another key. The original map
retains its contents. `registered` checks the value after a command.
A printed map field omits its entries. Use the command history or a
concrete example to recover the relevant values.

To check a saved object after replacement or removal, see
[Borrow a dictionary value](how-to/borrow-dictionary-values.md).
That experimental ownership check also covers mutable reference values.

The prover tracks which keys are present, the value at each key and the collection's count.
For example, the second insertion below succeeds exactly when the keys differ.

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

Use the default or capacity constructor for `Dictionary<TKey,TValue>` and `HashSet<T>`.
For a parameter, write `[DefaultComparer] Dictionary<int,int> d` or
`[<DefaultComparer>] s: HashSet<int>` to promise that callers use the default comparer.
The prover skips mutable inputs without that promise. Two compatible parameters can be the
same collection. A change through either reference then affects both. A method or loop
with an array-only `Prove.Modifies` declaration cannot write to a collection it received
on entry. It can still create and fill a new collection.

An optimized C# loop that builds an index with `seen[nums[j]] = j`
can use [automatic loop invariants](proofs.md#dictionary-lookups-in-a-loop).
This also covers a lookup that returns on a match before each insertion.
When the array length is known and the final loop test fits the execution
budget, the prover runs the scan exactly. This preserves the distinct key
count for inputs such as `[1, 2]` and `[1, 1]`. The inferred bound on
`Count` alone cannot distinguish these inputs.

For a dictionary with supported numeric keys and values, an annotated
loop can carry changes across iterations. The prover checks the loop
body with an arbitrary dictionary satisfying the invariants. Aliases
refer to the same dictionary. State the facts you need about membership,
stored values and `Count` separately. The count at the loop head is
nonnegative. Zero excludes every key, but a positive count alone does
not identify the keys.

Use `ContainsKey`, the indexer getter and `Count` in invariants and
`Contract.ForAll` or `Contract.Exists` predicates. Guard an indexer read
with membership unless the key is already known to exist. Keep
`TryGetValue` in the body because it writes its output argument.
See the [Two Sum proof](proofs.md#dictionary-lookups-in-a-loop).

F# `Map` and `Set` updates produce a new value. You can start from a parameter, an empty
collection, `Set.singleton`, or a list literal with `Map.ofList`, `Set.ofList` or `set`.

```fsharp
[<Prove>]
let tryFind (m: Map<int,int>) k =
    match Map.tryFind k m with
    | Some v -> m.ContainsKey k && m.[k] = v
    | None -> not (m.ContainsKey k)
```

| Collection | Supported operations |
| --- | --- |
| Dictionary | `Count`, `ContainsKey`, indexer get/set, `Add`, `TryAdd`, `TryGetValue`, `Remove`, `Clear` |
| HashSet | `Count`, `Contains`, `Add`, `Remove`, `Clear`, [set algebra and comparisons](#hashset-algebra) |
| F# Map | count, isEmpty, containsKey, add, remove, find, indexer and tryFind |
| F# Set | count, isEmpty, contains, add, remove, union, intersect, difference, subset and superset checks, structural equality |

Keys can be integers through 64 bits, enums, bools, chars or strings. Values can also be
`Half`, `float` or `double`. Dictionary `out` parameters require scalar values. Duplicate
dictionary adds, missing indexer keys, null dictionary keys and negative capacities fail
the proof. A dictionary indexer assignment replaces an existing value.
For the same key, `TryAdd` returns `false` and leaves that value alone.
An unchanged count therefore does not establish that the dictionary was
untouched. Use `Prove.Modifies` to check which writes are allowed.

On successful return, the resulting `Dictionary` or `HashSet` count must
fit in a nonnegative `Int32`. The prover checks the result of each update.
A new key needs room for another entry, while replacement can keep the
same count. The model omits backing storage and resizing. A proof does
not guarantee that enough memory is available for the operation.

For collection parameters, the count covers at least the distinct keys found on entry.
For bools and 8- or 16-bit keys, each distinct missing key also lowers the maximum count.
The solver leaves other entries unspecified, so a reported count alone may be insufficient
to reconstruct a counterexample. Replay skips non-null collection parameters. Specs that
build their own collections can be replayed.
Custom comparers, iteration and collection operations inside quantified predicates are
unsupported. See the [C#](../tests/csharp/Collections.cs) and [F#](../tests/fsharp/Collections.fs) tests.

### HashSet ownership

For the experimental [HashSet ownership check](how-to/borrow-sets.md),
use `[Borrowed]` for reads, `[BorrowedMut]` for edits or `[Owned]` to
transfer a set. A merge that can retain mutable references consumes the
source. Check membership separately with the algebra below.

### HashSet algebra

For a worked example with two references to the same object, follow
[the application register guide](how-to/check-hashset.md).

Use `IntersectWith` when applicants must also be eligible. Save the
expected membership before changing the set. An arbitrary ID checks that
every qualifying applicant stays and everyone else leaves.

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

A subset check alone would allow clearing the entire set. Replacing
`IntersectWith` with `UnionWith` also breaks the rule. For eligible IDs
`{1, 2}` and applicants `{2, 3}`, the union keeps ineligible applicant 3.

- `UnionWith`, `IntersectWith`, `ExceptWith` and `SymmetricExceptWith` update
  the receiver. Aliases see the update. Both `s.ExceptWith(s)` and
  `s.SymmetricExceptWith(s)` empty the set. Use `new HashSet<int>(s)`
  for an independent copy.
- `IsSubsetOf`, `IsProperSubsetOf`, `IsSupersetOf`, `IsProperSupersetOf`,
  `Overlaps` and `SetEquals` compare contents. Use `==` for reference identity.
- The argument and copy source can be an exact `HashSet<T>`. A subclass
  can change enumeration or the count exposed through an interface, even
  with the default comparer. For an input used as a source, establish its
  runtime type as above when the application guarantees it. A set made
  with `new HashSet<T>` already has the exact type. No element count
  bound is needed for a set source.
- Integral arrays and exact numeric lists with supported integral keys
  can also supply the elements when their length is proven to be at most
  eight. Duplicates count once, even in a symmetric difference. General
  `IEnumerable<T>` sources and custom comparers are unsupported.

The model checks set contents and logical writes on successful return.
A materialized `HashSet<T>` must fit in a nonnegative `Int32` count.
Intermediate sizes used by comparisons such as `SetEquals` can be larger.
A proof does not guarantee that a large allocation succeeds. The model omits capacity
and resizing and conservatively treats algebra calls as potential
allocations under `NoAlloc`. Set algebra supports up to ten independent
input sets per key type. The separate limit of 64 possible alias
arrangements can apply sooner for mutable inputs. See the
[HashSet tests](../tests/csharp/HashSetChecks.cs).

### F# set algebra

Try the [beneficiary selection guide](how-to/check-beneficiaries.md)
to trace one batch and find a missing eligibility check.

Suppose an applicant must be eligible and must be absent from the exclusion
list. Represent people by stable IDs. The following proof checks both
directions of the rule for any ID, including one absent from every set.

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

`noNewBeneficiaries` checks that adding exclusions cannot add beneficiaries.
An empty result would pass that check alone. Replacing the intersection in
`beneficiaries` with a union breaks `exactBeneficiaries`. For example, with
eligible IDs `{1, 2}`, applicants `{2, 3}` and no exclusions, ID 3 would
receive a benefit without being eligible.

Use `Set.isSubset` or `Set.isSuperset` when equality is allowed. The
`isProperSubset` and `isProperSuperset` variants require a difference.
The corresponding instance methods, `+` for union, `-` for difference and
F# structural `=` and `<>` work too. Equal counts alone do not imply equal sets.

The prover tracks each named key and counts the remaining keys by which
inputs contain them. For two sets this accounts separately for keys in
both inputs and keys unique to each one. Each additional independent
input doubles the number of combinations. Algebra supports up to ten
input sets per key type in a proof. This limit counts input sets, not
elements. Intermediate results can be reused and combined. Conversion
with `Set.ofList` still requires a list literal.

## Other limits

[Purity checks](specs.md#checking-purity) detect writes to existing memory, including
writes through aliases. A proof can take one scalar by reference when all other inputs
are scalars passed by value. Possible aliases with other references, spans or fields can
cause a skip. Initializing a fresh object is allowed. Writing to a field of an object
passed to its constructor is still a side effect.

The CLI reports `Console.Write`, `Console.WriteLine` and the simple F# console calls
below as side effects during a purity check. More complex I/O can cause a skip.

For F# console logging, the CLI and the [VS Code extension](https://marketplace.visualstudio.com/items?itemName=novian.dotnetprove)
recognize standalone `printf` and `printfn` statements with
literal text or one `int` constant, argument or local printed with `%A`, `%d` or `%i`.
For checks of ordinary postconditions, the verifier assumes the console write
completes normally without changing program state. Custom formatters, other
argument types and computed arguments can still cause a skipped proof.

DotNetProve models static constructors that store constants, null, field-less F# union cases
and compiler-generated lambda caches (C#'s `<>c`, F#'s `@_instance`). It can also prove a helper
whose type initializes a single static readonly field with `new object()` or a simple object
such as a record constructed from literals and defaults. This exception covers non-generic
classes with automatic layout that derive directly from `object`. Both the helper's class and
the allocated class must meet those restrictions. Their value-type fields must be primitive
scalars, enums or nullable versions of those types. The allocated class must have no static
constructor, finalizer or invariant. Its constructor may only copy arguments into its fields
and call the base constructor. A helper that reads the resulting static field still needs
a model for its value.

For F# unions, the prover follows the compiler's initialization flag into the file's
startup code. It checks the invariant when a `static let` creates a case from constants.
A getter can use the stored value when only that initializer writes it. See
[UnionStartup.fs](../tests/fsharp/UnionStartup.fs). This covers straight-line startup
code for one union with direct case factories. A proof using those values also
requires the file initializer to pass on its own. An invariant that reads a later
static value during initialization can prevent this. Other calls and writes to unrelated
types still prevent the prover from using the initialized values.

DotNetProve **skips** specs that reach other unsupported static constructors.
It also skips a read of a mutable static
field that another assembly outside the proof could set. This includes public fields, protected
fields in externally visible types, and internal fields accessible to a friend assembly outside
the proof.

The prover models `Math.Abs(int)` and `Math.Abs(long)` directly. For each overload
it checks that the argument differs from the type's minimum value, whose
absolute value would overflow.

The same limit applies to unmodeled members of `String`, unsupported collections and generic
types, `stackalloc` and virtual calls on an open hierarchy. A skipped spec counts as a failure
and the report explains what stopped it.

Hardware intrinsics: `IsSupported` is taken as false, so what is proved is CoreLib's software path,
not the AVX/NEON one your machine runs.
