---
name: dotnet-prove
description: >-
  Use DotNetProve to prove C# or F# properties or find counterexamples.
  Use for questions about every allowed input, escaping exceptions, Zero Catch.Run and Catch.RunAsync, cancellation, NoThrow, Throws, MustThrow, integer overflow, business
  invariants, linked list middle node and two-pointer walks, reversal, rotation, insertion sort and merge sort, iterative and recursive sorted list merging, cycle detection, shared tails, tree inversion and child permutations, trees with array or list children, indexed child edits, subtree moves and recursive pruning, binary search tree validation and deletion, node identity and acyclicity, trie prefix queries, binary grid connectivity, inherited object invariants, interface contracts, non-numeric
  business rules, decision tables, workflow discovery,
  state transitions, guarded command histories, checked workflow invariants, F# records, unions, active patterns, Choice, functions and
  computation expressions, exact F# list filters, filter monotonicity,
  decimal list totals, F# set algebra, C# HashSet algebra, F# list transformations and pairwise checks, symbolic user IDs,
  separation of duties, retry safety, MCP, contract inference, determinism,
  race conditions, concurrent calls, async/await lost updates, double reservations, lock ordering, deadlocks, atomic updates,
  equivalence after optimization, mutation testing, contract dependencies and specification strength, purity,
  ownership inference, use after move, mutable borrows, owned fields and returns, partial moves, array element borrows, disjoint mutable spans, reborrowing span arguments, stale List<T> and ResizeArray views, borrowed dictionary values, HashSet ownership, queue and stack ownership, borrowed F# collection values, iteration lifetimes and span enumerators, dependent lifetimes for returned spans, sibling lifetimes, shared mutable references, allocation guarantees, third-party library shims, contract discovery, or diagnosing a failing or skipped dotnet prove check.
---

# Verify a .NET property

## Choose a claim

For [business rules](https://onurgumus.github.io/DotNetProve/how-to/business-rules.html), distinguish a decision on
one input, a property of every reachable history, and the effects of a command.
For discovery, start with the real transition and initial state. For a stated
requirement, write an independent check even when discovery omits it.

State the guarantee, the allowed inputs and the source of each assumption.
Look for existing specs, project build settings and repository proof commands.
Keep the claim independent of the implementation. Ask which incorrect
implementation could still pass it. For example, a zero discount is always
within bounds but rarely implements the requested pricing rule.

| Question | Check |
| --- | --- |
| Does a business rule always hold? | A static boolean spec marked `[Prove]` or `[<Prove>]` calling the actual implementation. Use `Prove.Assume` for justified input constraints. |
| Does a workflow rule hold for every finite command history? | Use [StateMachine](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#order-state-machines) on a Boolean spec of the state, a transition, or a state and one observed-command flag. Use the actual transition function and a justified initial state. Use a fieldless case, an enum member or a pure initializer such as `nameof initial`. Give the initializer a distinct name from every state case and enum member. For [data-carrying states and guards](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#guards-and-data-carrying-states), write an explicit spec. F# unions and closed C# record hierarchies can carry multiple fields on states and commands. Check both acceptance and rejection at a `when` boundary. Choose `nameof Command.Approve` for any approval or `"Approve(Manager)"` for one role. Preserve any payloads that affect decisions. |
| Does every input match exactly one rule? | Use a [decision table](https://onurgumus.github.io/DotNetProve/how-to/specs.html#checking-decision-tables) with `[DecisionTable]` or `[<DecisionTable>]` and a named `Prove.Rule` per predicate. Return a Boolean comparing the actual decision with the intended outcome to check policy correctness too. |
| Can an async worker lose an update across an await? | Use [Prove.ConcurrentAsync](https://onurgumus.github.io/DotNetProve/how-to/concurrency.html#async-workers) once in a synchronous `[ConcurrentProve]` Boolean spec. Pass two to four task-returning delegates. Check the returned values and shared state after the join. |
| Can concurrent calls race, lose an update or deadlock? | Use experimental [ConcurrentProve](https://onurgumus.github.io/DotNetProve/how-to/concurrency.html) on a static Boolean spec. Use [symbolic inputs](https://onurgumus.github.io/DotNetProve/how-to/concurrency.html#symbolic-inputs) of type `int` or `bool` and leading `Prove.Assume` calls for the intended domain. Set up the shared object, call `Prove.Concurrent` once with [two to four delegates](https://onurgumus.github.io/DotNetProve/how-to/concurrency.html#three-and-four-workers), and check the results and final fields. |
| What do callers owe and what does the method guarantee? | `Contract.Requires` and `Contract.Ensures`. Check affected callers too. |
| Does an implementation accept every permitted input and keep the interface guarantee? | Use a [contract class](https://onurgumus.github.io/DotNetProve/how-to/specs.html#interface-contracts) and check each implementation assembly. Keep base and derived invariants together. Open dispatch still needs a known receiver. |
| Which exceptions may escape? | Use [Throws](https://onurgumus.github.io/DotNetProve/how-to/specs.html#allowing-specific-exceptions) once per permitted exact type. Normal returns are allowed. Check that a helper used by contract has a matching or narrower list or `NoThrow`. |
| Does every invalid input throw the expected exception? | Use [MustThrow](https://onurgumus.github.io/DotNetProve/how-to/specs.html#requiring-an-exception) on a separate spec calling the validator. Restrict inputs to the invalid domain and check the exact exception type. A normal return, FailFast or a different exception fails the claim. |
| Can a method throw on valid inputs? | Use [NoThrow](https://onurgumus.github.io/DotNetProve/how-to/specs.html#checking-for-exceptions). Check the domain including entry guards. A helper used through its contract needs its own promise. A missing promise alone gives no throwing input. |
| Can intermediate integer arithmetic wrap? | Use [NoOverflow](https://onurgumus.github.io/DotNetProve/how-to/specs.html#checking-integer-overflow) or a checked operation. Catching or allowing an overflow still violates `NoOverflow`. A final result in range can hide earlier overflow. |
| Does an optimization preserve results? | Use [EquivalentTo](https://onurgumus.github.io/DotNetProve/how-to/specs.html#comparing-two-implementations) with an independent reference, or compare both in a boolean spec. Keep the original domain. |
| Would a spec catch a wrong boundary or operation? | Run [mutation analysis](https://onurgumus.github.io/DotNetProve/how-to/specs.html#checking-spec-strength-with-mutations) with `mutate_project` or `dotnet prove Rules.dll --mutate --only eligible --report json`. Select the implementation. |
| Which guarantees do callers rely on? | Call `mutate_contracts` or run `dotnet prove Rules.dll --mutate-contracts --only Discount --report json`. Select the callee and build with `CONTRACTS_FULL`. |
| Can mutable state affect the result for fixed arguments? | Use [Deterministic](https://onurgumus.github.io/DotNetProve/how-to/specs.html#checking-determinism). Check writes separately. |
| Can the method write existing state or allocate? | `Pure` checks writes. `NoAlloc` checks allocations. A fresh array can pass the first and fail the second. |
| Can a caller use a moved buffer or a stale view? | Check [ownership transfers](https://onurgumus.github.io/DotNetProve/how-to/specs.html#checking-ownership-transfers) with `[Owned]`, `[Borrowed]`, `[BorrowedMut]`, `[return: Owned]` and `[return: BorrowedFrom(nameof(data))]` in a matching experimental build. |
| Can a reference outlive its ZeroCSharp arena scope? | See the experimental [NoEscape check](https://onurgumus.github.io/DotNetProve/how-to/specs.html#checking-arena-lifetimes). |

For [mutable linked nodes](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#linked-node-identity-and-order),
use `Prove.Assume(Prove.Acyclic(head, nameof(Node.Next)))` only for a justified
acyclic domain. Include null. Save `var before = Prove.Nodes(head);` before
calling the actual method. For reversal return
`Prove.SameNodes(result, before.Reverse())`. This checks identities even with
duplicate values. You can also save `var expected = Prove.Nodes(head).Reverse();`
before the call. Supported projections can use locals on either side of
the call. Always capture the input identities first. Test a two-node
chain whose original head becomes the tail. The node markers throw at
runtime. Treat a failed induction as unresolved and check any reported
short chain by reference identity.

For [reordered segments](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#reordering-chain-segments),
compose `Take`, `Skip`, `TakeLast`, `SkipLast`, `Reverse` and `Concat` on the
saved snapshot. Use nonnegative constant counts. Moving the last node to
the front gives `before.TakeLast(1).Concat(before.SkipLast(1))`. Check
two nodes for lost links and three for the direction of rotation. A direct
recursive call needs a strict suffix and a full permutation spec.

For [read-only node selection](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#selecting-a-node-by-position),
compare the returned reference with `nodes.ElementAtOrDefault(nodes.Count() / 2)`
for the later middle or use `(nodes.Count() - 1) / 2` for the earlier one.
Use a saved `Prove.Nodes` snapshot. Check null, a singleton and two distinct
nodes with equal values. Snapshot counts are mathematical lengths. Keep
claims about executable LINQ overflow separate.

For [linked-list cycle detection](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#detecting-cycles-in-linked-lists),
use `bool expected = !Prove.Acyclic(head, nameof(Node.Next));` and compare
the method result with `expected`. Keep cyclic inputs in scope by omitting
any acyclicity assumption. Check null, a self-loop, a prefix leading to a
cycle and a chain of distinct nodes with equal payloads. A repeated concrete
state can show nontermination. A failed induction leaves the claim open.

For [two chains with possible sharing](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#shared-tails-in-linked-lists),
assume acyclicity separately for each input on the same link. Keep identical
heads, disjoint lists and shared suffixes in the domain. For read-only queries
use `Prove.Nodes` with LINQ set operations and `ReferenceEqualityComparer.Instance`,
then `FirstOrDefault` or `LastOrDefault`. Compare references. A repeated state
can witness nontermination. A failed induction alone leaves the result open.

For [merging sorted chains](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#merging-sorted-linked-lists),
assume acyclicity on each input, `Prove.Disjoint(a, b)` only if justified,
then `Prove.Sorted` on each using the same signed integer field. Save
`Prove.Nodes(a).Concat(Prove.Nodes(b))` before the call. Check both
`Prove.Sorted` and `Prove.SameNodeSet` on the result. Include equal keys
and empty inputs. If sharing is allowed, check a shared singleton before
claiming the method terminates with a valid chain. For [direct recursion](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#recursive-calls-on-disjoint-chains),
use the same spec. Check that each call receives disjoint chains of smaller
total length. For [multiple calls](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#ownership-across-recursive-calls),
track the original nodes behind each result. Reusing an old head or
accessing links inside a result can leave the proof open. Report the
assumption of sufficient stack space.

For [linked-list sorting](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#sorting-a-linked-list),
assume acyclicity and keep unsorted inputs in scope. Save `Prove.Nodes`
before the call and check `Prove.Sorted` and `Prove.SameNodeSet` on its
result. Include duplicate keys and a descending pair. For insertion sort,
check a reversed comparison on `[1, 0]` and a lost prefix on `[0, 1]`.
The spec allows either order for ties. For merge sort, check the helper
as part of the caller proof. A part passed directly to the helper must
be provably a singleton. A failed helper induction alone leaves the
caller unresolved. Report stack and allocation assumptions.

For [binary tree transformations](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#binary-tree-identity-and-mirroring),
use `Prove.IsTree` only when cycles and shared children are excluded.
Snapshot with `Prove.TreeNodes` before mutation. Use `Prove.Mirrored` to
check inversion at every node or `Prove.SameTree` for preservation. Include
a tree of depth three to expose a swap that only changes the root.

For [child permutations](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#rearranging-children-at-every-node),
name two to eight distinct child fields in `Prove.IsTree`. Snapshot
`Prove.TreeNodes` and pass the original source field for each output
slot to `Prove.PermutedChildren`. Test a sparse tree with a grandchild
to detect repeated visits through aliases. Report the assumption of
sufficient call stack.

For [array or list children](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#trees-with-array-or-list-children),
use `Prove.IsTree(root, nameof(Node.Children))` only when every node has
a non-null collection and non-null children have unique paths. Snapshot
`Prove.TreeNodes` before the call and check `Mirrored` or `SameTree`.
Include null slots, a child with two distinct leaves and an empty root.
Report the stack assumption and any unresolved traversal step.

For [indexed child edits](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#editing-child-collections),
use `ChildInserted`, `ChildRemoved`, `ChildReplaced` or
`ChildRemovedAtEveryNode` with a `TreeNodes` snapshot. For insertion or
replacement, check that `IsTree` on both inputs and `DisjointTrees` are
justified, including separate mutable lists. Keep invalid positions in
scope unless the caller guarantees a valid slot. Include insertion at
the end and a missing slot at the parent that exists in a descendant.
For `NoOverflow`, check slot zero with any unsigned index arithmetic.
Restoring the final index can hide an intermediate wrap.
Report the assumptions of successful growth and sufficient stack.

For [subtree moves](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#moving-a-subtree),
use `IsForest`, snapshot both parents with `ForestNodes` and check
`ChildMoved`. Confirm that every node owns its list. Test reordering
within one parent using the index after removal, and a move under a
grandchild that must leave both lists unchanged. Only assume
`DisjointTrees` or `CanMoveChild` when guaranteed by callers. Report
unresolved search induction, stack and growth assumptions.

For [binary search tree validation](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#strict-in-order-tree-keys),
assume only `Prove.IsTree`. Compare the validation result with
`Prove.StrictlyIncreasingInOrder(root, nameof(Node.Key))`. Include invalid
trees, a duplicate, a grandchild that violates an ancestor bound and
both integer extremes. The recursive check assumes sufficient stack.
A failed induction about the helper leaves the claim open.

For [binary search tree deletion](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#removing-a-key-from-a-binary-search-tree),
assume a tree with strictly increasing in-order keys. Snapshot `Prove.TreeKeys`
before mutation and call `Remove(key)` on that snapshot. Check both strict
ordering and set equality on the returned tree. Include absent keys and
roots with two children. A set alone hides duplicate replacements. When
both children change, check that their results stay separate. Report the
assumption of sufficient call stack.

For [array-backed C# tries](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#prefix-sets),
use `Prove.PrefixSet<T>` alone in a parameterless static void spec. Name
insertion, exact search and prefix search in that order. State the inclusive
alphabet and maximum length. This checks nonempty keys over sequential
histories from a fresh instance. Test a proper prefix before insertion
and check that inserting it preserves a longer word. Inspect the history
verdict separately from constructor initialization. The marker throws at runtime.

For [connected components](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#counting-connected-components),
start a single-input C# spec with `Prove.Assume(Prove.BinaryGrid(grid, maxRows, maxColumns))`.
Use justified dimension limits and compare the optimized traversal with
`Prove.Components4(grid, '1')` or `'0'` as appropriate. Query the expected
count before the traversal. Check diagonal contact and duplicate visits.
Grid markers throw at runtime. A skipped traversal or failed induction
leaves the count unresolved.

Check the matching annotation file before using a specialized attribute.
When a marker is missing, use an explicit spec if it expresses the same claim.
For concurrency, use a matching build and annotations. An ordinary `[Prove]`
spec that calls the workers in sequence cannot establish schedule safety.

Read the [C# example](references/csharp.md) or [F# example](references/fsharp.md)
for annotation setup and a worked proof. For contracts and `Pure`, append
`CONTRACTS_FULL` to the proof build's `DefineConstants` so the compiler emits
the checks. Avoid changing production build behavior just to run a proof.

For arrays of records with [nullable checking](https://onurgumus.github.io/DotNetProve/how-to/specs.html#nullable-annotations)
enabled, use `Line[]` for inputs with every slot filled. Use `Line?[]` in C#
or `(Line | null)[]` in F# when missing lines are allowed. Check callers and
writes through aliases. A new reference array starts with null slots.
For [record arrays held in fields](https://onurgumus.github.io/DotNetProve/reference/support.html#records-in-array-slots),
check for null elements on input objects even when the field declares `Line[]`.
Two fields can share an array with each other or with a parameter.

For [F# active patterns and Choice](https://onurgumus.github.io/DotNetProve/reference/support.html#f-active-patterns-and-choice),
match the actual pattern and check each branch against the original input.
Include a boundary that distinguishes adjacent cases. Check the payload
as well as the case. For nested `Choice` values, follow the selected case
at each level. Use `=` for contents and `obj.ReferenceEquals` for identity.
Check whether two choices share a mutable record payload, even when the
choices themselves are distinct. For `StateMachine`, use a pure initializer
for a choice state and observe an outer command case such as `"Choice1Of2"`.
Check acceptance separately. Workflow record payloads inside choices must
be immutable. Replay the selected payload at each level, reusing nested
choices with matching identity labels even when their outer commands are
distinct. A skipped pattern body or unsupported custom equality leaves the
claim unresolved.

For [F# records with option or Result fields](https://onurgumus.github.io/DotNetProve/how-to/check-managers.html),
match every case. Compare stable IDs when distinct objects can represent
the same person. Keep rejection cases in the proof domain. A check of a
direct relationship leaves longer cycles open.

For [immutable records across calls](https://onurgumus.github.io/DotNetProve/reference/support.html#preserving-immutable-data-across-calls),
check the original and updated values separately. Include a case with a
shared mutable child when testing preservation. For a
[list of F# records](https://onurgumus.github.io/DotNetProve/reference/support.html#f-lists-options-and-results),
check the length and compare the relevant fields at an arbitrary valid
index. Handle the empty list separately. Use `obj.ReferenceEquals` for
identity. Two positions can refer to the same record. Check non-null
elements at every position when passing a list to a contracted helper
or storing it in a field. A fresh list element can share a caller's child.
A skipped result leaves that identity question open. Whole-list structural
equality of records remains unsupported.

For [mutable records in lists](https://onurgumus.github.io/DotNetProve/reference/support.html#mutable-records-in-lists),
check a write at one index and a read at another. Distinct indices can
hold the same object, even across two lists. Include a direct argument
that aliases an element. For a contracted helper, check an untouched
field and test a caller that would fail if it missed the write.

For [F# list callbacks](https://onurgumus.github.io/DotNetProve/reference/support.html#references-in-list-callbacks),
test repeated references and distinct inputs. Check filter membership
before changing the field that determined it. Check writes to captured
state in callback order. The ordered model handles known lengths up to
64. For arbitrary lengths, a map can forward its argument or a captured
sealed object. Report the scope of the proof.

For [record filters](https://onurgumus.github.io/DotNetProve/reference/support.html#filtering-lists-of-records)
on arbitrary-length F# list parameters or record fields, use non-null
elements and simple field tests. Compare the saved result with a second
filter after a write through an alias. For a mutable list field, save the
original list with `let` and check both branches of a conditional replacement.
Replay counterexamples that depend on how many unread
elements passed the predicate.

For [`List.forall` and `List.exists` on records](https://onurgumus.github.io/DotNetProve/reference/support.html#checking-record-list-predicates),
use simple field tests over non-null elements. Include the empty list and
a decisive element at an arbitrary valid index. If an alias can write,
compare the saved Boolean with a fresh scan. A field value marked
`at scan` describes what the predicate saw at that point in the method.

For [F# record searches](https://onurgumus.github.io/DotNetProve/reference/support.html#finding-the-first-record),
test two distinct matches and check the first with `obj.ReferenceEquals`.
Include a repeated reference and search again after a write. Check the
`None` path for `List.tryFind`. For `List.find`, prove a match still exists
at the call, especially if an alias can write after an earlier guard.
If a miss is intended, check the `KeyNotFoundException` path.

For an F# `let` binding or a read-only view, check whether an alias can still change the data. A string
has stable UTF-16 contents. A read-only span over a character array can
observe writes to that array. An invalid array index through
`IReadOnlyList<T>` throws `ArgumentOutOfRangeException`. Direct indexing
throws `IndexOutOfRangeException`. When testing a selected reference, include
the case where both choices name the same object. For a captured F#
`let mutable`, check what the closure sees after reassignment.

For [inferred field writes](https://onurgumus.github.io/DotNetProve/reference/support.html#inferring-field-writes-across-calls),
test callers with distinct and shared arguments. For a nested write like
`holder.Account.Balance`, check whether two holders share the same account
or another argument names it. Distinct holders can share mutable state.
Check both sides of a conditional write. Save the guard before the call if the helper can change
it. Check that the field stays unchanged on the path that skips the write.
Use a postcondition when the caller needs the new value after a write.

For explicit ownership contracts, check the callee and every intended caller.
Add `[CheckOwnership]` to callers without marked signatures. Entry owners
and mutable loans assume exclusive access including reachable mutable
children. Test a second alias and a move on one branch. A mutable loan
allows writes and reborrowing during a call. Check that the caller can
reuse its owner and cannot reuse a stale view. An owned result must come
from a live owner or fresh allocation. Check old aliases after a handoff.
For borrowed results, test each possible source and a child read after
the parent moves.

For [owned fields and returned loans](https://onurgumus.github.io/DotNetProve/how-to/specs.html#move-a-buffer-into-a-field),
mark the caller too. A field annotation alone selects no methods. Test a
saved alias after an `[Owned]` store, replacement on one path and a cycle.
Use `[return: BorrowedMutFrom(nameof(box))]` with a `[BorrowedMut]` input
for an exclusive view. Check a read after the parent is accessed again.
For a [partial move](https://onurgumus.github.io/DotNetProve/how-to/specs.html#move-one-field-out)
use a direct `Interlocked.Exchange(ref pair.Left, null)` on an independent
`[Owned]` field of an owned parent. Check a second take, an old alias and
whole-object use after a conditional refill. Test independent sibling
writes with distinct constructor inputs and a counterexample with shared
children. If independence is unknown, leave extraction unresolved.

For [array loans](https://onurgumus.github.io/DotNetProve/how-to/specs.html#borrow-array-elements-and-slices),
check adjacent and overlapping primitive array slices with `AsSpan(start, count)`.
Test a saved element after a whole-array move. Unknown offsets can overlap.
Reference array stores move an owner. Reads borrow it shared because slots
can alias. Check bounds and nulls separately.

For a [returned array slice](https://onurgumus.github.io/DotNetProve/how-to/specs.html#return-a-span-tied-to-an-array),
pair `Span<T>` with `[BorrowedMutFrom]` and a `[BorrowedMut]` array.
Use `[BorrowedFrom]` for `ReadOnlySpan<T>`. Name every possible source.
Test overlapping writes and a move after the call. A helper that does
more than slice can affect the entire array.

For [span arguments](https://onurgumus.github.io/DotNetProve/how-to/borrow-spans.html),
pass a by-value `[BorrowedMut] Span<T>` or `[Borrowed] ReadOnlySpan<T>` of
primitive elements. Tie a returned `Slice` to the named span parameter.
Test a nonzero parent offset, overlapping arguments and parent reuse
before and after the last child access. Unknown offsets may overlap.

For [list ownership](https://onurgumus.github.io/DotNetProve/how-to/borrow-lists.html),
test a saved `CollectionsMarshal.AsSpan` view across `List<T>.Add` or
F# `ResizeArray<T>.Add`, including through a `[BorrowedMut]` helper.
Reacquire the view after structural edits. Test a stale enumerator and
a separate numeric copy. Reference element stores move mutable objects
and reads borrow them shared. Check bounds and exceptions separately.

For [Zero collection ownership](https://onurgumus.github.io/DotNetProve/reference/support.html#zero-collection-ownership),
supply the matching Zero core and BflatLib. For array slices, use the
optimized forwarding overloads and check an overlapping range as well
as adjacent slices. Test an `ArenaList<T>` span
after editing a copied handle, then reacquire it. Use `[BorrowedMut]` for
writable inputs. Check growth through an outer `ArenaList<T>` copy inside
an object scope. Only a known scope-local handle can safely pass the
`Add` check there. Pair a scope-local queue with an outer queue that
tries to retain a scoped item. Check arena resets separately.

For [dictionary ownership](https://onurgumus.github.io/DotNetProve/how-to/borrow-dictionary-values.html),
justify `[DefaultComparer]` on inputs. Test a saved reference from the
indexer or `TryGetValue` after replacement and removal, including through
aliases. Treat `Remove(key, out value)` as shared access to the object.
Test both branches of a direct `TryAdd`. Success moves a mutable value,
failure leaves the owner live. Check key existence separately.

For [HashSet ownership](https://onurgumus.github.io/DotNetProve/how-to/borrow-sets.html),
justify `[DefaultComparer]` and check for user-defined equality. Test both
branches of a direct `Add` or `Remove` with a saved enumerator. Success ends
the borrow. A mutable item moves on insertion. A copy, `UnionWith` or
`SymmetricExceptWith` can retain mutable references, consuming the source
set. Require a known exact source for set operations.

For [queue and stack ownership](https://onurgumus.github.io/DotNetProve/how-to/own-queue-items.html),
pair `[OwnedElements]` with `[Owned]` or `[BorrowedMut]` only when entries
own disjoint mutable graphs. Check duplicate insertion, use of an earlier
peek after removal, and both branches of a direct `TryDequeue` or `TryPop`.
An unknown input may hold the same object twice. Check empty cases separately.

For [F# collections](https://onurgumus.github.io/DotNetProve/how-to/borrow-fsharp-collections.html),
treat list heads and map values as shared. Test each possible source of
a two-list queue and a newly added map value. Pair the correct
`BorrowedFrom` declaration with one that omits a source.

For [iteration lifetimes](https://onurgumus.github.io/DotNetProve/how-to/iteration-borrows.html),
test a fresh borrow on each pass and a saved alias after the back edge
or loop exit. Check a span enumerator's `Current` reference after `MoveNext`
and compare with a scalar copied beforehand. The experimental rule
conservatively confines new borrows to the compiled iteration. Check
bounds, termination and iterator protocol separately.

Use `MethodImplOptions.NoInlining` on F# ownership signatures, including
those in referenced F# libraries. Keep those libraries beside the specs
or pass them with `--ref`. A borrowed result needs a tracked source. If a
check reports `a borrowed result requires a tracked source`, mark the
factory of that source `[return: Owned]`. Combine
with `[NoEscape]` for arena disposal. Verify each named verdict with
DotNetProve 0.1.8 or newer and the matching annotations.

Use the [ownership guide](https://onurgumus.github.io/DotNetProve/how-to/check-ownership.html)
to check a copy in C# or F#. Save the original field value before editing
the copy. A saved reference can observe the same edit.

For [fresh and borrowed results](https://onurgumus.github.io/DotNetProve/reference/support.html#fresh-and-borrowed-results),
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
For a [conditional assignment](https://onurgumus.github.io/DotNetProve/reference/support.html#when-a-helper-can-skip-the-assignment),
check that the field keeps its original reference when the helper skips
the store. Include a case where both references already name one object.
For [successive assignments](https://onurgumus.github.io/DotNetProve/reference/support.html#reading-between-reference-assignments),
check the reference saved between writes as well as the final fields.
Pass the same receiver twice to test whether the second write overwrites
the first through another argument.
For [reference and scalar writes](https://onurgumus.github.io/DotNetProve/reference/support.html#combining-reference-and-scalar-writes),
check which child each write reaches before and after replacement.
Test both shared and distinct children. Use a postcondition for the
new scalar value when the caller needs it.

For [exact F# filters](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#checking-an-exact-filter),
use `Prove.IsFilterOf(source, result, predicate)` from the matching
`annotations/Prove.fs`. State the expected rule independently with a
pure predicate. Check a missing match, a duplicate and a changed cutoff.
For [filter monotonicity](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#raising-a-filter-cutoff),
use `Prove.IsSubsequenceOf(earlier, later)` to allow new matches while
preserving order and duplicates. Include equal cutoffs and test a strict
boundary. Check exact eligibility separately. Use the same input list and
predicates that give equal answers for equal values. Separate lists or
string identity tests need a proven length of at most eight on each side.

For [F# lists of records with decimal totals](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#filtering-records-by-a-total),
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

For [C# dictionaries](https://onurgumus.github.io/DotNetProve/reference/support.html#dictionaries-maps-and-sets),
use `[DefaultComparer]` on inputs only when justified. Check the old value
as well as the count when distinguishing replacement from a rejected
`TryAdd`. Count bounds apply on successful return. A symbolic count
alone does not show that a dictionary of that size can be allocated.
For [loops over numeric dictionaries](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#dictionary-lookups-in-a-loop),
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

For [C# HashSet algebra](https://onurgumus.github.io/DotNetProve/reference/support.html#hashset-algebra),
use `[DefaultComparer]` only when justified. For an input passed as the
source of a set operation or copy, establish the exact runtime type
to exclude custom enumeration. Record membership at an arbitrary key
before mutation. Include shared references, empty inputs and overlap.
Use `SetEquals` for contents and `==` for identity. A subset check alone
allows losing every member. Reproduce a failure with local sets when
the reported counts alone do not identify the keys.

For [F# set algebra](https://onurgumus.github.io/DotNetProve/reference/support.html#f-set-algebra),
use stable keys. Check `Set.isSubset after before` to rule out new members.
For an exact rule, compare `Set.contains` at an arbitrary key with an
independent condition. Equal counts can hide a replacement. Include
overlap and empty inputs. Algebra supports up to ten input sets per key
type. Replay a concrete failure with sets built from literals when a
reported input count leaves the keys unknown.

For [F# list transformations](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#comparing-a-list-before-and-after-a-map),
use a read-only `List.map` and compare the original and updated lists with
`List.forall2` in an optimized build. Check preserved fields and the intended
change separately. A nondecreasing total can hide a missing update.
Mapping evaluates every element. A pair predicate can return false before
it reaches a length mismatch. Check a faulty update and any overflow.

For [F# computation expressions](https://onurgumus.github.io/DotNetProve/how-to/check-computation-expressions.html),
use the real builder. Check the result on both success and failure. A
`Contract.Assert` after `let!` applies only when the builder runs that
continuation. A failure in a generated `Invoke` can point to this assertion.
Supply a concrete callback whose compiled body is available.

For loops and recursion, distinguish an explicit input bound from induction.
For C# `Prove.UpTo`, supply a nonnegative constant. A bound of zero still
checks empty inputs. Report the bound with the result.
For [backward merge and sorted array compaction](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#merging-and-compacting-sorted-arrays),
try optimized C# without loop markers. State prefix order in the spec with
`Contract.ForAll`. Check merge multiplicities using an arbitrary cutoff.
For compaction, compare membership of an arbitrary value before and
after the call and check strict output order. A failed inferred invariant
alone leaves the claim unresolved.

For an unbounded claim, look for an invariant preserved by each step and a
decreasing measure. For scalar field updates in a loop, try proving
untouched fields unchanged with just the counter invariant. Check whether
an earlier iteration can enable a write, including through an alias.
Specify facts about fields that can change in the invariant.
See the [proof patterns](https://onurgumus.github.io/DotNetProve/concepts/proofs.html).

## Check specification strength

Run ordinary proofs first. For important pricing, eligibility or authorization
boundaries, suggest [mutation testing over MCP](https://onurgumus.github.io/DotNetProve/reference/mcp.html#check-specification-strength)
as an optional follow-up. Keep it separate from routine verification.
Use `mutate_project` with the saved project path and implementation method,
or `mutate_contracts` with the callee method. Start with one method to limit
cost. Pass `widths: [32,64]` when both matter. If the tools are unavailable,
use the matching CLI commands above. Check `errors` and the returned rows
even when `expectationsMet` is false. An empty report leaves the question open.

For static scalar leaf methods, inspect
`mutations` for each selected width. A surviving change has a distinguishing
input even though its direct Boolean specs still prove. Check that input
against the intended domain and add an independent requirement if justified.
Rebuild and rerun both commands. A killed change has a failing spec. An
equivalent change needs no distinguishing test. Report uncovered and
inconclusive results separately. Check that the compiled assembly contains a
direct `[Prove]` call, especially with F# inlining. Killing every generated
change leaves untested operations and indirect callers open.

For [contract dependencies](https://onurgumus.github.io/DotNetProve/how-to/specs.html#which-guarantees-do-callers-need),
build with `CONTRACTS_FULL`. Use `--mutate` to check body edits against
unchanged contracts and direct specs. Use `--mutate-contracts --only Discount
--report json` to omit individual `Ensures` clauses in callers. Inspect
`contracts[].callers` at each width. A required clause prevents a failure
under a weaker summary. That failure can be impossible for the real body.
A preserved proof covers just the observed callers and one omission at a
time. For an invariant-only failure in a caller without nested loops,
contract mutation retries the failed checks from entry for up to two
iterations. A failure there can establish `required`. If the result stays
`inconclusive`, inspect the invariant and the individual caller messages.
Keep `Requires` and the intended public guarantees intact.

## Proof shims

When a dependency blocks a proof and a model is justified, use the
[CLI shim option](https://onurgumus.github.io/DotNetProve/reference/cli.html#proof-shims) with the real application
and original dependency available. Keep the model separate. Identify any
omitted effects and test a faulty example. Report the `shims` list and
`conditional` status explicitly. Counterexamples also depend on the model.
A successful model run leaves the real library behavior unverified.

## Check a race or deadlock

1. Identify what callers share and which outcome would be wrong. Check
   return values as well as final fields. Two callers can both report
   success even when the final stock looks valid. Pick the worker count
   that exposes contention, such as three callers for two free slots.
2. Use a synchronous static Boolean `[ConcurrentProve]` or `[<ConcurrentProve>]`
   spec. Construct the shared receiver once. Pass two to four delegates
   to one `Prove.Concurrent` or `Prove.ConcurrentAsync` call. Use real worker
   methods. Put justified assumptions on `int` and `bool` inputs at entry.
   Check [supported synchronization](https://onurgumus.github.io/DotNetProve/how-to/concurrency.html#supported-synchronization)
   and [async coverage](https://onurgumus.github.io/DotNetProve/how-to/concurrency.html#async-coverage). A delay,
   external I/O or overlapping child tasks cannot be modeled by silently
   replacing them with `Task.Yield()`.
3. Follow the [MCP race walkthrough](https://onurgumus.github.io/DotNetProve/reference/mcp.html#check-a-race-and-its-fix).
   Call `prove_project` with the **spec name** or `prove_temporary` with a
   complete source file against a public API. With the CLI, select the spec via `--only` and use
   `--report json` for the same fields.
4. Check each method, width and status. Report `checks[].concurrency`,
   the starting state and the property. For a refutation read the `inputs`
   and `steps` in `problems[].schedule` together. Identify which
   reads, yields, resumptions and writes explain the result. For a deadlock
   read `problems[].message` for each wait site and lock owner in the cycle,
   even if another worker can progress. Older reports may only have the
   text in `counterexample`. Automatic replay skips concurrent schedules.
5. When asked to fix the code, rerun with the same shared objects, worker
   count, domain and postcondition. A proof covers those interleavings
   under sequential consistency. Weak memory and extra callers remain
   outside the claim. Unsupported operations and [exploration limits](https://onurgumus.github.io/DotNetProve/how-to/concurrency.html#what-the-proof-covers)
   leave it unresolved.

## Build and check

If the [DotNetProve MCP server](https://onurgumus.github.io/DotNetProve/reference/mcp.html) is available and the project
and spec are trusted, use `prove_temporary` for a throwaway check of a public
API. Send a complete C# file or F# module with a spec. Annotations are supplied.
Use `prove_project` for existing checks. Both build saved files in Release.
Inspect each `status`, `diagnostics` and `problems`. An expected failure or
skip can satisfy `expectationsMet`. Check a referenced project's invariants
separately when the result depends on them.

For [exception contracts over MCP](https://onurgumus.github.io/DotNetProve/reference/mcp.html#check-exception-contracts),
check that the server advertises `NoThrow`, `Throws` and `MustThrow`.
Read `discover_rules` suggestions in `discovery.methods[].suggestions`.
Keep the complete `Throws` list. Verify rejection with a separate
`MustThrow` spec on the invalid inputs using `prove_temporary` or
`prove_project`. Confirm that each named check appears at every requested
width. Older servers can silently omit these checks.

Use `discover_rules` on an unannotated transition with the intended `initial`
state or initializer. Review `discovery.methods[].advice` for invariants,
witnesses, draft specs and incomplete results. Discovery alone cannot
establish the intended policy. Pass `widths: [32,64]` when both widths matter.
A workflow spec belongs in the same type or module as its step. Check the requested
method, width and individual statuses even when `expectationsMet` is true.
If a marker is missing or the server returns “No spec named”, confirm the
project and spelling, then use the matching checkout CLI. Use the CLI for
discovery or multiple widths when those options are absent from MCP.
See the [expense workflow](https://onurgumus.github.io/DotNetProve/reference/mcp.html#discover-and-verify-a-workflow).

Use the repository's tool and SDK when available. The prover reads compiled
IL. Rebuild after each edit and use the actual output DLL containing the specs.
For the C# example in a project named Specs targeting .NET 10, run these
commands from the project directory.

```sh
dotnet build -c Release
dotnet prove bin/Release/net10.0/Specs.dll --only DiscountRoundsDown
dotnet prove bin/Release/net10.0/Specs.dll
```

- `--only` matches the exact, case-sensitive method name. Run the relevant
  assembly without the filter before claiming the whole suite passed.
- Use [`--infer`](https://onurgumus.github.io/DotNetProve/how-to/specs.html#inferring-contracts)
  with `--only` to suggest preconditions and postconditions. A proposed guard
  can narrow the domain. Check it against the intended inputs and callers,
  then rebuild and prove the edited code without `--infer`.
- If a check needs more objects than modelled, retry with a larger
  [`--object-limit`](https://onurgumus.github.io/DotNetProve/reference/support.html#following-object-references).
  The default allows four additional objects per type. Exhaustion leaves
  the claim open.
- Native integers default to the host width. Use `--widths 32,64` when both matter.
- If the CLI is unavailable and you have a DotNetProve checkout, replace
  `dotnet prove` with `dotnet run -c Release --project /path/to/DotNetProve/src/DotNetProve --`.
  Use the .NET 10 SDK or newer and Z3 on PATH, in `Z3`, or via `--z3`.
- Prefer the checkout matching the prover for `annotations/` and `docs/`.
  When using a symlinked skill, resolve its directory and look two levels up
  for the checkout. The online [CLI](https://onurgumus.github.io/DotNetProve/reference/cli.html)
  and [spec guide](https://onurgumus.github.io/DotNetProve/how-to/specs.html)
  describe the main branch.

## Discover contracts

For [typed exception checks](https://onurgumus.github.io/DotNetProve/how-to/specs.html#allowing-specific-exceptions), test guards even when they precede `Ensures`. Postconditions must be safe to evaluate on normal returns. Check object invariants on escaping throws and count modeled exception creation under `NoAlloc` even when caught.

For [.NET exception handlers](https://onurgumus.github.io/DotNetProve/how-to/specs.html#catching-exceptions), check which exceptions escape after C# `catch` or F# `with` runs. Test the fallback result separately. A handler can catch a subclass and rethrow its original type. Custom filters and `finally` remain unresolved. Native Zero does not run ordinary catch handlers.

For [Zero Catch.Run](https://onurgumus.github.io/DotNetProve/how-to/specs.html#recovering-with-zero-catch.run), check each target with its own core library and SDK references. Test the error and the result together. On failure, `out` gets the default value and `ref` keeps earlier writes. On WebAssembly, check the selected core for recovery support and the host for `try_table`. SDK 0.25.0 and earlier terminate on a throw. Leave unsupported callbacks and uncertain processor fault recovery open.

For [Zero Catch.RunAsync](https://onurgumus.github.io/DotNetProve/how-to/specs.html#awaiting-zero-catch.runasync), await the call directly in a static `Task<bool>` spec. Check a factory throw and a fault after `Task.Yield()` separately. WebAssembly can consume a completed task but cannot suspend. Use a synchronous wrapper to check a rethrow with exception attributes. A sequential proof leaves scheduling open.

For [cancellation](https://onurgumus.github.io/DotNetProve/how-to/specs.html#checking-cancellation), use a Boolean input to check both fixed token states. Zero can inspect a returned `Task.FromCanceled` on WebAssembly. Awaiting it inside the callback throws `TaskCanceledException`, and a requested token's `ThrowIfCancellationRequested()` throws `OperationCanceledException`. Both require recovery support on WebAssembly. Use the exact escaping type for `Throws` and `MustThrow`. Leave live sources, timers and registrations open.

To infer [Throws or NoThrow](https://onurgumus.github.io/DotNetProve/how-to/specs.html#discovering-contracts), use `--suggest` with the relevant widths. Review the full list as one declaration. It covers the existing domain, including failures of recognized argument guards when inferring exception types. A list cannot establish `MustThrow`. Rebuild and rerun discovery after accepting a precondition. Discovery withholds suggestions that depend on a separate contract proof.

For unannotated C# or F# methods, use `dotnet prove Specs.dll --suggest` with a build that supports [discovery](https://onurgumus.github.io/DotNetProve/how-to/specs.html#discovering-contracts). Review proposed safety conditions with the API owner and check external callers. A proved implementation property may be stronger than the intended API. Rebuild and check accepted annotations without discovery. No suggestions is an inconclusive outcome.

For [business invariant discovery](https://onurgumus.github.io/DotNetProve/how-to/specs.html#discovering-business-invariants), run `--suggest --only Apply --suggest-initial Pending` on a workflow, using its actual method and initial state. If you omit the start, confirm the named zero enum value, first declared F# union case or record returned by `initial ()`. For record workflows, inspect the starting fields and review inferred relationships such as requester and approver being different. Review **Invariant** findings and **Witness** paths against the intended policy. Use `--suggest-specs` for copy-only candidates, then compile and prove accepted specs without discovery. For Boolean decisions, check the positive case separately from necessary conditions. An incomplete graph establishes no workflow rules.

Discovery respects nullability metadata and skips standalone null checks by default. Use `--suggest --suggest-null-checks` when reviewing nullable or unannotated parameters. Keep any null guard needed to evaluate a bound safely.

Read the [evidence labels](https://onurgumus.github.io/DotNetProve/how-to/specs.html#reading-a-discovery-result) before proposing edits. **Suggested** can include preconditions projected from a helper, collection bounds or result guarantees. It can exclude valid inputs or overstate a result. Keep a verified range condition and any postcondition that depends on it together. Use `CONTRACTS_FULL` to retain callee contracts. **Required for proof** points to something to review. **Refuted** identifies a failing execution or caller. **Incomplete** leaves open questions after the per-method budget (default 1000 ms, set with `--suggest-budget`). Never report a hint as proved or apply it automatically. A solver-checked safety condition still needs domain review.

## Interpret and iterate

- **Counterexample** — Record the input and failing obligation. Check the
  requirement, assumptions, integer widths and rounding. Read each JSON
  `explanations` path with its own input and matching source. The steps are
  symbolic. For managed F# Boolean specs, VS Code can [draft an Unquote test](https://github.com/OnurGumus/DotNetProve/blob/main/vscode/README.md#generate-an-unquote-regression-test)
  for a concrete false return. A [short F# list witness](https://onurgumus.github.io/DotNetProve/reference/cli.html#f-list-counterexamples)
  can include record fields, union tags and exact decimal amounts. Check the
  first differing input position for an exact filter or the first lost
  match for filter monotonicity. A length alone leaves
  the elements unknown. When a list example compares string references,
  use replay on trusted code. Unquote drafts are disabled because literals
  can change sharing. Use symbolic paths on native Zero targets.
  Fix the implementation when requested and rerun the same claim.
  For verification-only requests,
  report the finding. Use `--replay` only for trusted code when execution is
  appropriate. It runs the assembly and dependencies with your permissions.
- **[Symbolic IDs](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#symbolic-identities)** — Use `uint64` or an F# type abbreviation for arbitrary unsigned 64-bit IDs. For separation of duties check both the inequality and preservation of the original requester. Match user labels to their numeric IDs within each history. Incomplete identity coverage leaves the rule unresolved.
- **State machines** — Inspect the command history including an empty prefix. For [constructor guarantees and command histories](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#constructor-guarantees-and-command-histories), check alternate constructors, copies and public `init` setters. Replay the stored values using valid construction and initialization steps. Consider `default(T)` for struct payloads. Reuse the same command instance when the witness says so. In nested command payloads, matching labels such as `#1` identify the same object across the history. Different labels require separate instances even when the fields agree. A failed transition reports the prior state. A seen command may have been ignored. The 256 reachable combination limit, unsupported code and unknown answers leave the claim unresolved. Start with the rule alone. The prover can infer and verify [integer bounds](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#automatic-bounds-for-workflow-states) on state fields and [comparisons across nested payloads](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#comparing-fields-and-nested-payloads) in the same case. Check the null case separately when a bound includes a non-null condition. A hypothetical predecessor on a skipped check has unknown reachability. If a stronger fact is needed, add a [checked invariant](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#strengthening-a-workflow-with-a-checked-invariant) to the spec with `[<Invariant(nameof validState)>]` or `[Invariant(nameof(ValidState))]`. Supply a pure static Boolean helper of the state in the same module or type. Verify the annotated spec again. Each helper must hold initially and after every step. Check the named helper if the failure comes from it. An inconclusive induction followed by six commands without a witness leaves the claim open. A safety proof gives no eventual progress guarantee.
- **[Identity, retries and balances](https://onurgumus.github.io/DotNetProve/concepts/proofs.html#identity-retries-and-balances)** — Check distinct users and preservation of the original owner separately. Equality, inequality and three-field integer sums can be inferred in a data-carrying state case. Widen operands in the spec to catch wraparound. Run DotNetProve 0.1.8 or newer with `--infer --only <spec>` for additional field preservation checks. A missing preservation result leaves that claim open. Use an explicit edge rule to enforce it.
- **Event-sourced workflows** — A retry can preserve state and still request a duplicate write. Track the actual decision to persist in the step result and check it against the prior state. For a [finite model extracted from an aggregate](https://github.com/OnurGumus/DotNetProve/blob/main/experiments/fcqrs/README.md), list the sampled inputs and excluded effects. Replay a failing history through the real decision and fold functions when trusted. Keep the model proof separate from claims about arbitrary inputs or journal delivery.
- **Decision tables** — Review gap and overlap inputs, then rerun to check row reachability. An unreachable row is an error. A solver timeout leaves reachability unresolved. Keep distinct rules independent unless the policy explicitly gives them priority.
- **Check for vacuity even on success** — Investigate [vacuity diagnostics](https://onurgumus.github.io/DotNetProve/how-to/specs.html#checking-for-vacuous-proofs).
  Contradictory preconditions fail the proof. Redundant preconditions and
  unreachable assertions produce warnings. Check that representative legal inputs reach
  the claim. Never exclude a counterexample solely to make a proof pass.
- **Skipped, timed out or no checks found** — Report the claim as unresolved.
  Check the DLL, filter, markers and build constants. For unsupported code,
  consult the [supported model](https://onurgumus.github.io/DotNetProve/reference/support.html).
  Explain any bounds or simplifications introduced.
- **Success** — Read the individual verdicts. Exit zero means expectations were
  met. For a CI proof, run without `--suggest` and require `proved` for the
  requested signature at every required width. A [discovery scan](https://onurgumus.github.io/DotNetProve/concepts/self-verification.html#when-can-a-run-with-no-checks-succeed)
  can succeed with no proof checks. A `ProveFails` check can succeed by finding an expected failure or skip.
  Reserve it for testing the checker. When a reason is given, every problem
  must match a nonempty alternative separated by `|`. Use a failure description
  or a specific assignment such as `n = 5`. A solver `unknown` alongside a
  counterexample still fails the test. See the [examples](https://onurgumus.github.io/DotNetProve/concepts/self-verification.html#what-makes-an-expected-failure-pass).
  Keep warnings visible.

Report the command, property, domain, relevant widths, and any counterexample
or unresolved check. Distinguish verified claims from assumptions about
dependencies. Invariants of types in referenced assemblies can be trusted
without checking their constructors. Verify those assemblies separately when
the conclusion depends on them.
