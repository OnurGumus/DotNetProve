# Linked lists and trees

Use this page to look up which specs and which implementations the prover accepts
for linked lists and trees. To learn how to write one of these specs, start with
[linked lists](../topics/linked-lists.md) or
[binary trees](../topics/binary-trees.md). Those pages also explain the markers,
such as `Prove.Nodes`, with small examples.

| You want to check | Look here | How to write it |
| --- | --- | --- |
| Reversing, cutting or reordering one list | [Linked node transformations](#linked-node-transformations) | [Guide](../topics/linked-lists.md#linked-node-identity-and-order) |
| Whether a list has a cycle | [Read-only walks](#read-only-walks-with-possible-cycles) | [Guide](../topics/linked-lists.md#detecting-cycles-in-linked-lists) |
| Which node a method returns, such as the middle | [Indexed queries](#indexed-queries-on-one-chain) | [Guide](../topics/linked-lists.md#selecting-a-node-by-position) |
| Where two lists join | [Queries on two chains](#read-only-queries-on-two-chains) | [Guide](../topics/linked-lists.md#shared-tails-in-linked-lists) |
| Merging two sorted lists | [Splicing sorted chains](#splicing-disjoint-sorted-chains) | [Guide](../topics/linked-lists.md#merging-sorted-linked-lists) |
| Sorting one list | [Sorting a single chain](#sorting-a-single-chain) | [Guide](../topics/linked-lists.md#sorting-a-linked-list) |
| Mirroring or preserving a tree | [Binary tree transformations](#binary-tree-transformations) | [Guide](../topics/binary-trees.md#binary-tree-identity-and-mirroring) |
| Trees with more children | [Several child fields](#trees-with-several-child-fields), [collections](#child-collections) | [Fields](../topics/binary-trees.md#rearranging-children-at-every-node), [collections](../topics/binary-trees.md#trees-with-array-or-list-children) |
| Adding, removing or moving children | [Child edits](#indexed-child-edits), [subtree moves](#subtree-moves) | [Edits](../topics/binary-trees.md#editing-child-collections), [moves](../topics/binary-trees.md#moving-a-subtree) |
| Binary search trees | [Order predicates](#tree-order-predicates), [ordered updates](#ordered-tree-updates) | [Order](../topics/binary-trees.md#strict-in-order-tree-keys), [removal](../topics/binary-trees.md#removing-a-key-from-a-binary-search-tree) |

These words are used throughout:

| Term | Meaning |
| --- | --- |
| Chain | The nodes you reach from a head by following one field until null. |
| Snapshot | The saved result of `Prove.Nodes`, `Prove.TreeNodes` or a similar marker. |
| Suffix | The end part of a chain, such as `2 → 3` in `1 → 2 → 3`. A strict suffix is shorter than the whole chain. |
| Alias | A second reference to the same object. |
| Cursor | A variable that walks along the links. Its stride is the number of links it moves at a time. |
| Payload | The data in a node, as opposed to its links. |
| Induction | How the prover covers every length or size: a fact holds at the start, and no step can break it. |
| Self-call | A recursive call of a method to itself. |

If the prover can't complete an induction and has no concrete failing input, the
claim is **unresolved**. Your code can still be correct.

## Linked node transformations

This section is about the [node identity check](../topics/linked-lists.md#linked-node-identity-and-order)
on one list.

**The spec** is a static Boolean C# method with one nullable node parameter. In
this order, it must:

1. Assume `Prove.Acyclic` with a literal field name or `nameof`.
2. Save `Prove.Nodes`.
3. Call a transformation on the original head.
4. Return `Prove.SameNodes`.

**The node class** must be a simple class with a nullable field of its own type.

**The transformation** must be in the same assembly as the node. It is either a
static method, or an instance method on a fresh stateless receiver, such as
`new Solution()` where `Solution` has no fields.

### Expected sequences

The expected sequence can combine these LINQ operations on the same input
snapshot: `Take`, `Skip`, `TakeLast`, `SkipLast`, `Reverse` and `Concat`. For
example, `old.TakeLast(1).Concat(old.SkipLast(1))`.

- Counts can be nonnegative `int` constants. For `Take` and `Skip`, you
  can also use the original snapshot's `Count()` or divide that length
  by a positive integer constant, as in `old.Take(old.Count() / 2)`.
- Each node may occur at most once in the result.
- The [segment checker](../topics/linked-lists.md#reordering-chain-segments)
  limits the expanded expression to 128 nodes after simplification. This limit
  applies to the spec expression and doesn't depend on the length of the list.

A separate [indexed filter](../topics/linked-lists.md#short-prefixes-and-regularly-spaced-nodes)
can use `old.Where((_, i) => i % step == offset)` directly on the input
snapshot. Use a noncapturing lambda, a positive integer constant for
`step`, and a constant from zero through `step - 1` for `offset`.
You can join two such filters with `Concat` when the step is the same
and the offsets differ. Indices and lengths are mathematical integers
in the proof. Indices start at zero.
This describes a sequence of identities. It gives no overflow guarantee
for an executable LINQ iterator.

### Captured node selectors

The [adjacent exchange and stable grouping specs](../topics/linked-lists.md#adjacent-nodes-and-stable-groups)
use optimized C# and one captured value. The prover checks the captured
field and the selector body. Other closure layouts can leave the claim open.

- For indexed `Select`, snapshot the input with `Nodes(head).ToArray()`.
  Select `before[i ^ 1]` if `(i ^ 1) < before.Length`, otherwise the
  current node. Use the same snapshot for the length, index and source.
- For stable grouping, pass an additional signed integer pivot. Use
  `OrderBy` on a Boolean comparison of an integer node field with the
  pivot and materialize it before the call. The implementation may
  allocate two sentinels using empty parameterless constructors. It
  must advance the head argument and maintain distinct tail cursors.
  Internal links of completed groups must stay unchanged.

These proof snapshots have mathematical lengths. The ordinary restrictions
below on payload operations and allocation have the grouping exception
described here.

### Local variables in the spec

After the leading shape assumptions, the prover tracks these through local
variables: inputs, snapshots, supported LINQ expressions and the single
transformation result.

- Take each input snapshot before the call. A new snapshot of either input after
  merging would observe different links and is rejected.
- LINQ operations on a saved snapshot can come before or after the call. For
  example, two separate `Nodes` snapshots can be combined with `Concat` after
  merging disjoint sorted lists.
- General branches in the spec are unsupported. The exception is the
  short-circuit (`&&`) ordering check for sorted results.

### Supported implementations

The prover supports optimized pointer loads, copies, null branches and writes to
the selected field. The method must have one of these forms:

| Form | Requirements |
| --- | --- |
| One loop | The loop is guarded by a cursor that isn't null. |
| Counted prefix | The prover executes a short loop with a concrete signed integer counter and an arbitrary chain length. It supports integer literals, addition within range and signed comparisons. If any path remains open after 32 loop blocks across all paths, the check skips. |
| Indexed filter | The cursor starts at the first selected node, advances by the specified step and maintains the final links of earlier selected nodes. Links outside that processed selection stay unchanged. |
| Two joined indexed filters | Moving cursors advance by the common step. Earlier selected nodes have their final links. The exit must also establish the link between groups. |
| Reverse a suffix and rejoin a prefix | Start with unchanged links and a null previous node. Each iteration reverses one link and advances the cursor to its original successor. The exit must establish the requested node order. |
| One read-only loop, then link edits | For expected sequences that combine segments. The prover must establish each cursor's stride and that each dereference is safe. |
| Recursion | One direct self-call per path, on a strict suffix, before any link writes. The result must be a permutation of the whole input. Sufficient stack space is assumed. |

The simple loop form uses 64-bit logical node numbers and lengths on both 32-bit
and 64-bit targets. Segment boundaries and recursive summaries use mathematical
integers, which have no size limit.

### Unsupported

- cyclic input
- changing a tail shared by two lists
- payload operations
- object allocation within the transformation
- arbitrary helper calls
- other control flow

The prover can skip a valid implementation if it can't establish the segment
boundaries it inferred. A skipped induction check doesn't mean that some
execution fails.

### Copying chain values

A spec can call `Read(Build(values))` directly for a nonempty `int[]` on
32- and 64-bit targets. The static builder starts with null and prepends
`new Node(values[i], head)` while counting down from the last index to zero.
The constructor must store the integer and the successor unchanged in
instance fields. Keep the builder, node and reader in the same assembly.

The reader starts with an empty `List<int>` (F# `ResizeArray<int>`) and a
cursor at the head. The verifier checks the compiled guard and loop body
for an arbitrary prefix. Each iteration must append the next input value
once and advance the cursor. The reader returns `ToArray()` or passes it
directly to a static helper whose result it returns. The helper goes through
normal verification. See the [examples and negative cases](../../tests/csharp/ChainCopies.cs).

The check requires enough address space for the growing buffer and its
copy. A possibly empty array is unsupported because the runtime can share
empty results. Use this representation only for finite chains whose
behavior depends on the sequence of values. It does not check cycles,
external aliases or preservation of node identities.

### Read-only walks with possible cycles

This is for using [`Acyclic` as a Boolean answer](../topics/linked-lists.md#detecting-cycles-in-linked-lists).

**The spec** is a static Boolean method. Start it with
`Prove.Acyclic(head, nameof(Node.Next))` or its negation. Compare that value with
the result of a single Boolean method on the nullable input. The class and
receiver restrictions are the same as for
[linked node transformations](#linked-node-transformations). The marker throws at
runtime.

**The implementation** may:

- copy references, read the selected link and compare identities
- guard nulls and return early
- have a single loop, with cursors whose distances from the head advance by a
  fixed number of links per iteration. Starting offsets and speeds can differ.

Distances and iteration counts use mathematical integers. The prover can skip a
valid method if it can't infer a suitable bound on the number of iterations.

**Unsupported:** writes, calls inside the walk, decisions that depend on the
payload, and graphs with multiple outgoing links.

### Indexed queries on one chain

This is for [selecting a node by position](../topics/linked-lists.md#selecting-a-node-by-position)
without changing the list.

**The spec** assumes `Acyclic`, takes a `Nodes` snapshot and compares the returned
reference with one of these:

- `FirstOrDefault()`
- `LastOrDefault()`
- `ElementAtOrDefault(index)`

An empty sequence or an out-of-range index gives null. The sequence can use the
[operations above](#expected-sequences), such as `Skip` and `Reverse`. In a
read-only query the same node can occur at multiple positions.

**The index** is an `int` literal or a snapshot's `Count()`. The count can come
from a different LINQ expression over the same snapshot. You can subtract a
nonnegative constant and then divide by a positive constant, as in
`(nodes.Count() - 1) / 2`. Division truncates toward zero.

These operations on proof snapshots use mathematical integers, with no bound on
the list length. They only state what the result should be. They give no overflow
or exception guarantee for executing LINQ `Count()` on a real sequence longer than
`Int32.MaxValue`.

**The implementation** can follow the named link, test for null and use one loop
with constant strides. After every step, the prover checks the distances it
inferred and how many nodes must remain at least.

**Unsupported:** writes and helper calls.

A failed induction without a concrete failing list is inconclusive.

### Read-only queries on two chains

This is for questions about [two lists that may share nodes](../topics/linked-lists.md#shared-tails-in-linked-lists).

**The spec** takes two nullable heads of the same type:

1. Start with `Prove.Assume(Prove.Acyclic(...))` on each parameter in order,
   naming the same field.
2. Allow the two inputs to share nodes: leave out the `[SeparateInputs]` attribute,
   which requires separate storage for the inputs.
3. Save an expected reference using `Prove.Nodes` and LINQ `FirstOrDefault` or
   `LastOrDefault`. The sequence can use `Intersect`, `Union` and `Except` with
   `ReferenceEqualityComparer.Instance`. Specify the node type explicitly on each
   of these, as in `Intersect<ListNode>(…)`.
4. Return a reference comparison with the result of the actual method on both
   inputs in order.

**The implementation** may follow the selected link, copy pointers and branch on
null or reference equality. It can contain one loop guarded by a pointer test. The
prover can infer cursors that walk a list and, optionally, cross null once to
restart at an input head. Positions and segment lengths use mathematical integers.
More complex cursor motion can leave the induction unresolved.

**Unsupported:** calls inside the implementation, branches that depend on the
payload, mutations, cycles and comparers that compare values.

### Splicing disjoint sorted chains

This is for [merging two sorted lists](../topics/linked-lists.md#merging-sorted-linked-lists)
by relinking their nodes.

**The spec** takes two nullable inputs:

1. Assume `Acyclic` on each, using the same link.
2. Assume `Disjoint`.
3. Assume `Sorted` on each, using the same signed `int` field.
4. Save `Prove.Nodes(a).Concat(Prove.Nodes(b))`.
5. Call the transformation.
6. Return `Sorted` on its result, followed by `&&` and `SameNodeSet` against the
   saved sequence.

The markers are for proof builds only.

#### With a loop

- Use a single loop with a moving output cursor. The two arguments serve as the
  remaining heads.
- The loop can compare signed keys, branch on references and write links.
- You can allocate one fresh dummy node. Its constructor must be a trivial default
  constructor, or one that assigns the key and link from zero and null. The proof
  assumes the allocation succeeds.

The prover follows three nodes individually: the last output node and both remaining
heads. It treats the rest of each segment, when present, as an arbitrary nonempty
sorted chain. This covers all finite lengths.

**Unsupported:** field access inside those hidden parts, key writes, additional
allocations and helper calls. A failed induction leaves the claim unresolved.

#### With recursion

For [direct recursion](../topics/linked-lists.md#recursive-calls-on-disjoint-chains),
use the same spec. The prover supports multiple self-calls per path, without a loop
or allocation. It checks the two arguments after any link updates. Each call must
meet the input assumptions and receive fewer nodes in total than the call that
makes it. The proof assumes sufficient stack space.

[Ownership tracking](../topics/linked-lists.md#ownership-across-recursive-calls)
allows a later call to take an earlier result or a separate chain.

| The caller can | These remain unresolved |
| --- | --- |
| use the returned chain as a whole | reading or writing links inside the returned chain |
| read its first key, if it is nonempty | comparing its head with a saved member |
| update links outside the call's inputs | passing overlapping inputs |

### Sorting a single chain

**The spec** is the [sorting spec](../topics/linked-lists.md#sorting-a-linked-list):
assume `Acyclic`, save `Nodes`, call the method, then check `Sorted` on the
returned head and `SameNodeSet` against the snapshot. Use a signed `int` key field.
The empty chain and chains with one node must be preserved.

The spec leaves open whether nodes with equal keys keep their order, and how long
the sort takes.

#### With nested loops (insertion sort)

- Allocate a fresh dummy node with a null link and zero key.
- The outer loop advances the input argument one node at a time.
- The inner loop moves one cursor forward from the dummy through the sorted output,
  without writing links.
- Linking in the node must preserve every output node and leave the remaining input
  untouched.

The prover follows the cursor and its successor individually, and summarizes the rest
as sorted segments. Reading or writing inside a hidden segment is unsupported.

#### With recursion (merge sort)

The method can contain:

- an optional read-only pointer loop
- one cut, which sets a link to null. The split can be uneven.
- recursive calls on whole parts, in either order. A part that is proved to have
  exactly one node can go straight to the helper.
- a helper with two inputs, on the same type as the sort method. Both iterative and
  recursive helpers are supported. The helper must meet the
  [sorted-chain requirements](#splicing-disjoint-sorted-chains) for all disjoint
  sorted inputs.

The proof assumes sufficient call stack and successful allocation.

**Unsupported:** other mutations in the caller, and inspecting links after the cut.

## Binary tree transformations

This is for [mirroring or preserving a tree](../topics/binary-trees.md#binary-tree-identity-and-mirroring).

**The spec** takes one nullable root, assumes `IsTree`, saves `TreeNodes` and
compares one transformation with the snapshot. Name two distinct nullable fields of
the node type. The class and receiver restrictions are the same as for
[linked nodes](#linked-node-transformations).

**The implementation** can read and update the current root's links and recurse
directly on child subtrees. You can keep using a local reference after a field
update or a recursive call. The proof assumes sufficient call stack.

**Unsupported:** direct field access on a descendant, control flow that depends on
the payload, shared subtrees and cycles.

A failed structural induction, meaning induction over the size of the tree, is
unresolved.

### Preorder chains

For [in-place flattening](../topics/binary-trees.md#flattening-a-tree-in-preorder),
assume `IsTree` and save a recursive iterator with `ToArray()`. The supported
Release iterator yields the root, then enumerates each child recursively
in the order named by `IsTree`. The proof checks the generated iterator
state machine and can skip other compiler layouts.

Call a static void method, then use an array `foreach` to compare each
saved reference with the current node, check that its first link is
null and advance by the second link. Return whether the final node is
null. The implementation may walk the second links of the first subtree
to find its final free link. Only that link and the current root's fields
are exposed for updates. The proof assumes sufficient stack and successful
allocation for the snapshot.

In assemblies with object invariants, the general callback checker can
flag a generated iterator's `MoveNext` and cleanup methods as possible
writers through an interface. This can leave unrelated object contracts
open. The [traversal fixture](../../tests/node-traversal/Traversal.cs)
uses a separate proof assembly.

### Trees with several child fields

The [child order proof](../topics/binary-trees.md#rearranging-children-at-every-node)
accepts two through eight distinct nullable instance fields of the same node type.
This limit bounds the combinations of child presence checked at one node. Tree
depth is unrestricted.

- Use inline string constants such as `nameof(Node.A)`.
- Supply the original fields to `IsTree` in output slot order.
- Take the snapshot with `TreeNodes`.
- Use `PermutedChildren` with one source for each slot. Each source must appear
  exactly once.
- You can also pass `ChildOrder.Reverse` or `ChildOrder.Original` as the third
  argument. These have the same meaning as `Mirrored` and `SameTree`, respectively.

The same recursion and ownership restrictions apply. The
[in-order predicate](#tree-order-predicates) and
[ordered key updates](#ordered-tree-updates) require binary trees.

### Child collections

This is for [children stored in an array or list](../topics/binary-trees.md#trees-with-array-or-list-children).

**The spec** uses `IsTree(root, nameof(Node.Children))` with one `Node[]` or
`List<Node>` instance field that isn't null. Take `TreeNodes` before the call, then
check `PermutedChildren(result, before, ChildOrder.Reverse)` or use
`ChildOrder.Original` for unchanged slots. Each node keeps its identity.

- Null slots are allowed.
- Cycles, shared nodes and shared nonempty collections are excluded.
- The limit on the number of named child fields doesn't apply to slots.

**The implementation** can use one of these loops:

- one forward or backward index loop
- an array `foreach`
- the standard C# `List<T>` enumerator with its disposal block, which is what
  `foreach` compiles to

It can recurse directly on children, write the same child back to its slot, and call
`Array.Reverse` or `List<T>.Reverse` before or after the traversal. With these two
postconditions, the collection must keep its length.

**Unsupported:** custom enumerators, other exception handlers and arbitrary
reordering.

The proof assumes sufficient call stack. Small trees can supply concrete
counterexamples. Failure to establish a loop step alone leaves the claim open.

#### Overflow in child indexes

`NoOverflow` also checks addition and subtraction on child indexes. It decides
whether a result is signed or unsigned from the operands and from the local variable
that receives it. If the types conflict or give no evidence, both the signed and the
unsigned result must fit.

For example, subtracting one from zero into a `uint` local wraps, even if a later
addition restores the original slot. See the
[signed and unsigned edit tests](../../tests/csharp/ChildEdits.cs).

### Indexed child edits

This is for [inserting, removing and replacing children](../topics/binary-trees.md#editing-child-collections).

**The spec** has a nullable root and an `int` index. Insertion and replacement take a
third parameter, a nullable node. Assume `IsTree` for each tree on the same field,
followed by `DisjointTrees` when you supply a subtree. Empty arrays may be shared.
Lists must be separate across the two inputs, even when empty, because they can
change.

**The implementation** can return the root or update it in place. The prover follows
these operations, including through aliases:

| Collection | Supported operations |
| --- | --- |
| `List<T>` | `Insert`, `Add`, `RemoveAt`, indexed reads and assignments |
| Array | replacement of a slot, with a fixed length |

Storing a different node that isn't null into an array can remain unresolved when the
element type isn't sealed. The runtime array could require a derived type.

The proof assumes successful list growth and sufficient stack space.

#### Valid and invalid indexes

By default, check every index, including negative values. When the API requires an
existing position, add one of these before the snapshot:

| Assumption | Use it for | Allowed positions |
| --- | --- | --- |
| `Prove.Assume(Prove.HasChildSlot(root, index))` | root removal or replacement | existing slots |
| `Prove.Assume(Prove.CanInsertChild(root, index))` | insertion | existing slots, and the position immediately after the final slot |

Both assumptions require a parent that isn't null.

#### Recursive removal

Recursive removal checks all indices and uses the same index at every node. It
supports an edit before or after one child loop.

**Unsupported:** changing the list length during iteration, and recursively attaching
a shared subtree.

### Subtree moves

This is for [moving a child between two parents](../topics/binary-trees.md#moving-a-subtree).

**The spec** is a standalone Boolean method with two nullable parents, each followed
by an `int` index:

1. Start with `IsForest` on one `List<T>` field. Each node owns a distinct list that
   isn't null. Nodes can't share a list even if it is empty.
2. If callers guarantee it, add one of the optional assumptions below.
3. Snapshot both inputs with `ForestNodes`.
4. Call a `void` transformation and check `ChildMoved`. The insertion position is
   counted after removal.

| Optional assumption | Use it only when |
| --- | --- |
| `DisjointTrees` | the trees are genuinely separate |
| `CanMoveChild` | callers guarantee a legal transfer |

Without these, the implementation must handle invalid moves without changing either
list.

**The implementation** can change the lists of the two parents you supply. The proof
tracks aliases of those lists. It assumes sufficient stack and successful list growth.

A cycle check may call a static read-only search on the selected child and the
destination, which must not be null, before any edits. The search method must be on the
same type as the move method. The prover checks it by induction over the tree and one
forward indexed loop. A failed induction leaves the move unresolved.

**Unsupported:** shared child lists, graphs with multiple parents, parent pointers and
writes through a descendant reached by traversal.

### Tree order predicates

This is for [strict in-order keys](../topics/binary-trees.md#strict-in-order-tree-keys).

**The spec** assumes `IsTree` on the nullable root, saves
`Prove.StrictlyIncreasingInOrder` on an instance `int` field, and compares it with a
Boolean method on the root.

**The implementation** can call one Boolean helper on the same type, with a node and
two `long` bounds. The helper may read the current key and links, compare signed
values, branch, and call itself on either child. Both static methods and stateless
instance methods are supported.

The prover works out a contract for the helper, with an exclusive lower bound and an
exclusive upper bound in that order. It verifies the contract even for bounds the
caller might never use. A failed induction leaves the result open.

The proof assumes sufficient stack space.

**Unsupported:** mutations, shared descendants, cycles, and field reads inside a child
subtree, which the prover sees only as a summary.

### Read-only tree aggregates

For [queries over an unordered binary tree](../topics/binary-trees.md#read-only-tree-aggregates),
assume `IsTree` on two nullable links. Compare the result of a static
method directly with one of these expressions in an optimized C# spec.

| Input | Expression | Meaning |
| --- | --- | --- |
| Saved `TreeKeys` | `keys.All(k => k >= x)` or `keys.Any(k => k < x)` | Compare signed keys with the same captured `int` passed to the method. |
| Saved `TreeKeys` | `keys.DefaultIfEmpty(c).Min()` or `.Max()` | Use the integer constant `c` only if the entire tree is empty. |
| Recursive preorder iterator | `Walk(root).All(test)`, `.Any(test)` or `.LongCount(test)` | Apply an inline, noncapturing predicate to each node's two links. |

The iterator must yield the current node, then recursively visit each
child in the order declared by `IsTree`. The prover checks its compiled
body and the lambda. A link predicate can test for null or compare link
identities. A set of keys cannot supply node counts because keys may repeat.

The method can branch, read the current node, use signed `int` comparisons
and `Math.Min` or `Math.Max`, and add `long` counts. Each direct recursive
call must descend to a child and keep any threshold unchanged. Writes,
reads through a child, arbitrary helper calls, checked addition and
`[NoOverflow]` specs are unsupported. The proof assumes sufficient stack
and successful allocation. A node count fits `long` because each distinct
node occupies at least two reference slots in the address space.

### Recursive tree comparisons

Use an optimized C# or F# Boolean spec with one nullable root.
After assuming `IsTree` on two links, save the result of a static
recursive `Int64` reference function on the root. Assume that result
is at most a nonnegative `Int32` constant. Compare the `Int32` query
on the same root, widened to `Int64`, with the saved result.
The query can be static or use a fresh fieldless receiver with an empty
constructor. See [Maximum Depth](../topics/binary-trees.md#comparing-two-recursive-tree-queries).

Both functions may test for null, read the current node's child links,
recur on a child, branch on signed comparisons, add, subtract and use
`Math.Min` or `Math.Max`. A static scalar helper taking two integers of
the same type and returning that type may also perform these operations.
The verifier checks the helper body. It checks signed overflow for
checked arithmetic and for unchecked operations under `NoOverflow`.

The verifier proves that the reference returns a nonnegative value
no larger than the subtree's node count, hence zero on null. This check
precedes the result bound. At every recursive query call, the verifier
must establish that the child satisfies that bound. The proof assumes
a finite tree, sufficient call stack and successful allocation. A failed
induction step leaves the result unresolved unless a concrete example
demonstrates the error.

### Tree traversals with a stack

Use a separate Boolean spec with one nullable root and `Prove.IsTree`
on two child links. Save the result of a recursive `Int64` size function.
Assume the size is positive and at most a justified constant in two
separate calls. The verifier checks that the function counts all nodes.
Compare the public query with a recursive `Int32` reference called on
the same root with one or two constant integer arguments. The reference
must return zero on null. See [the walkthrough](../topics/binary-trees.md#comparing-a-stack-traversal-with-recursion).

The supported loop starts with one stack item containing the root and
those initial arguments. Its integer accumulator starts at zero.
Optimized C# can use `TryPop` with value tuples. F# can use `Count` and
`Pop` with reference tuples. The body can read the current node's links
and one integer field, branch, call scalar helpers and push each non-null
child once. The return must be the final accumulator. The comparison
supports 32- and 64-bit targets and assumes sufficient heap and call stack.

Small trees can reveal a counterexample and suggest addition or maximum.
For a proof the verifier checks every combination of present children and
symbolic child results. Recursive calls and pushes must agree on each
child's arguments. Zero-seeded arguments are checked as distances bounded
by depth. Other arguments range over all signed 32-bit integers. A sum
must stay between zero and the subtree size. A maximum may also include
the depth above that subtree. If these bounds or the reduction cannot be
established, the proof remains open.

### Postorder searches

`Prove.PostOrder(root)` enumerates nodes by identity. A null subtree is
empty. Visit the children in the field order given to `IsTree`, then
the node itself. The marker is for separate optimized proof builds.

For a [first-match query](../topics/binary-trees.md#finding-the-first-match-in-postorder),
take three nullable nodes of the same type. Assume `IsTree` on the root,
bound the traversal's `LongCount()` by a constant from 2 to 1,000,000,
and use `All` to require the declared runtime type throughout. Use two
`Contains` assumptions to establish membership, then require distinct
target identities. Nodes must inherit ordinary object equality and
hashing. Use a separate helper calling `First` with a predicate on
the two targets' membership in the current subtree.

The implementation uses a fresh dictionary from nodes to integers and
a stack of node and Boolean pairs. A visit schedules one finish and one
visit per present child. A finish can read results for present children,
store an integer on the current node or select that node. C# can use
`TryPop` and an early return. F# can wrap dictionary keys in `ValueSome`
and stop the loop when the answer is non-null. The verifier checks the
actual integer operations and the order of child visits.

The check supports 32- and 64-bit targets under ordinary collection
semantics and successful allocation. More than 64 distinct subtree
states, an unrecognized schedule or a predicate without a guaranteed
match leave the proof unresolved. The state limit is independent of the
number of tree nodes.

### Branch frequencies

A [branch frequency comparison](../topics/binary-trees.md#counting-matches-along-a-branch)
uses a nullable binary tree and an `Int32` parameter. Assume `IsTree` and
bound the recursive `Int64` node count by a positive constant up to 46,340.
The empty tree is allowed. The node has one signed integer value field.
Compare the public result with a recursive reference taking the same
arguments, a zero `Int64` accumulator and an `IEnumerable<long>` containing
one zero. No additional markers are required.

The reference uses `Append` for child histories and one LINQ `Count` with
a predicate on an earlier item and two captured scalar values. The
implementation seeds a fresh default `Dictionary<long, int>` with one zero.
The visitor can use a lookup helper returning zero on a miss, indexer
reads of present keys, and up to two writes per node. Zero counts may
remain in the table. Both visitors return zero on null. After the null
test, use straight-line arithmetic and one recursive call per child.
The verifier checks the actual operations, including helper bodies and
captured arguments.

For a limit of N nodes, at most N history items can match at each
nonempty visit. The result bound uses N squared, which must fit in
`Int32`. At depth d the accumulator magnitude must be at most d times
2³¹. Appended values must have magnitude at most N times 2³¹.
Use 32- or 64-bit targets. The proof assumes ordinary framework
collection behavior, successful allocation and enough call stack.
A failed induction without a concrete input remains unresolved.

### Ordered tree values

`Prove.TreeValues(root, key, order)` records an array of signed 32-bit
field values, including repeats. `TreeOrder.PreOrder` emits the root
before the children in `IsTree` order. `TreeOrder.Leaves` filters this
sequence to nodes with no children. A null child contributes nothing.

For [one or two trees](../topics/binary-trees.md#comparing-traversal-values),
declare nullable inputs and assume `IsTree` for each with the same two
links. Then save each recursive `Int64` node count in turn, assuming
positive size and a common constant upper bound separately. The verifier
checks the count function. Use `Enumerable.SequenceEqual` explicitly.
For one tree compare the returned array to the snapshot. For two trees
compare the Boolean result to equality of the two snapshots using the
same field and order. The roots may coincide.

The reader must create a fresh integer list and return its `ToArray()`.
It may use a stack with `TryPop` or a recursive visitor that takes the
list and a node. Branches can inspect child presence. The two-input
method must apply the same static reader to each input and use LINQ
sequence equality or a length check and an element comparison loop.
Other consumers and data-dependent traversal orders are unsupported.
The proof assumes ordinary framework collection behavior, successful
allocation and enough call stack. Use 32- or 64-bit targets.

### Tree traversals with a queue

In an optimized C# or F# Boolean spec, assume `Prove.IsTree` on two
child fields of a nullable root. Save `Prove.TreeLevels(root, key)`
where `key` names an `Int32` field. The snapshot contains one nonempty
array per depth, starting with the root. For each row, concatenate the
children of its nodes in the order of the two fields, omitting nulls.
This gives the next row. Equal values stay separate. A null root gives
an empty array.

The [level walkthrough](../topics/binary-trees.md#reading-a-tree-by-level)
shows both supported comparisons. Supply a positive constant upper bound
on the sum of row lengths using a signed 64-bit selector.

- Compare an `IList<int>` to a LINQ selection of the first or last value
  in each row using `SequenceEqual`.
- For a one-based index, first assume a nonempty snapshot, then bound
  the node count and the minimum and maximum keys in separate assumptions.
  Save an array of row sums. Compare the result to one plus the first
  index of its minimum or maximum. The bounds must keep every partial
  sum within `Int32`.

The query starts a fresh queue with the root if present. Each outer
iteration takes the queue length before processing any children. The
inner loop must dequeue one node per iteration and append its non-null
children in order. Supported counters include C# increasing and decreasing
loops and F# inclusive ranges. The verifier checks signed arithmetic,
calls to scalar helpers and the loop boundaries. It assumes successful
allocation on 32- and 64-bit targets. A different queue discipline or
an unrecognized expression leaves the check unresolved. See the
[first-value and minimum tests](../../tests/csharp/LevelQueries.cs).

### Tree membership

For an [unordered binary tree](../topics/binary-trees.md#searching-an-unordered-tree),
assume `IsTree` and compare a read-only Boolean query to
`TreeKeys(root, nameof(Node.Key)).Contains(key)` computed before the call.
The input may be null. Keys are signed integers and may repeat. Both
children can independently contain the same key. A direct recursive call
must use the same key and a strict child subtree. A search that discards
a subtree must justify that choice. Combining recursion and a loop in the
same query is unsupported. Recursive proofs assume sufficient stack.

### Ordered tree rotations

For [preservation during a rotation](../topics/binary-trees.md#preserving-keys-during-a-rotation),
take one nullable root. Assume `IsTree` and `StrictlyIncreasingInOrder`,
then save `TreeKeys` before calling the method. Leave the snapshot unchanged.
Check strict order on the returned root and use `SetEquals` to compare
the snapshot with its keys. Use the same signed integer field throughout.

The method may branch on references, retain aliases, and read and write
the two named links. The prover compares the in-order sequences of node
identities and untouched subtrees. It rejects shared or cyclic results.
A counterexample assigns consecutive keys in input order and shows the
tree in preorder with `_` for null.

Reading or changing keys, allocating nodes, helper calls, recursion and
loops are unsupported in this check. The prover explores at most 128 cases,
including intermediate splits. Exceeding that limit leaves the claim open.
A successful proof covers arbitrary finite tree depths.

### Ordered tree updates

For [search and insertion](../topics/binary-trees.md#searching-and-inserting-keys)
and [removal](../topics/binary-trees.md#removing-a-key-from-a-binary-search-tree),
write a standalone Boolean spec taking a nullable root and an `int` key.
Assume `IsTree` and `StrictlyIncreasingInOrder` on the input. Name the
same signed integer field throughout. Take a `TreeKeys` snapshot before
calling the method on the original root and key.

| Operation | Spec | Supported implementation |
| --- | --- | --- |
| Search | Compare the Boolean result with the snapshot's `Contains(key)` computed before the call. | A read-only loop can return early or move its cursor to a child. It must preserve the requested key and membership. |
| Node lookup | Compute `present` with the snapshot's `Contains(key)`. Check [the null and non-null cases](../../examples/algorithms/SearchBST/Proof.cs). | An iterative read-only descent returns the matching cursor or null. Use the same key field for ordering, snapshot and result. |
| Insert | Call `Add(key)` on the snapshot before insertion. | Recurse on original children. Allocate leaves using an empty parameterless constructor and assign the key. |
| Remove | Call `Remove(key)` on the snapshot before deletion. | Recurse on children or earlier results. A loop may follow one child field to a minimum or maximum. |

For both updates, ignore the return value of the snapshot edit. Check
`StrictlyIncreasingInOrder` on the result and compare the edited snapshot
with the result's `TreeKeys` using `SetEquals`. Both updates may change the
current root's key and links. A call on one child preserves the other
child's links and keys. The proof assumes enough stack and successful
allocation. Insertion may grow a child, so calling insertion again on its
result requires a separate termination argument and leaves the check open.

**Unsupported:**

- identity comparisons that involve a recursive result, or a cursor whose exact node
  the prover doesn't know
- writes inside child subtrees
- helper calls
- other loop bodies

A failed induction is unresolved.
