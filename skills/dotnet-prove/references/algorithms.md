# Loops and data structures

## Bounds and induction

For loops and recursion, distinguish an explicit input bound from induction.
For [recursive array updates](https://onurgumus.github.io/DotNetProve/topics/recursion.html#a-saved-counter),
a method-level `Prove.Modifies` and a single signed 32-bit or 64-bit
`Contract.OldValue` in the postconditions can supply a termination
measure. Check that every recursive call decreases it without going
negative. Try omitting the update. Use `Prove.Decreases` for multiple
snapshots or another measure. F# list parameters keep the list rules.

For C# `Prove.UpTo`, supply a nonnegative constant. A bound of zero still
checks empty inputs. Report the bound with the result.
For [counting matching elements](https://onurgumus.github.io/DotNetProve/topics/loops.html#counting-matching-elements),
keep the optimized C# `foreach` or `for` over a non-null `int[]` unchanged.
Compare a zero-based counter with one conditional increment to
`a.Count(x => x > limit)` in a separate spec using `System.Linq`.
Choose the predicate from the requirement. Check ties by changing only
the loop comparison. Include empty arrays and keep the length unrestricted.

For [read-only array searches](https://onurgumus.github.io/DotNetProve/topics/loops.html#read-only-array-searches),
try optimized C# without annotations for forward or backward element
tests, paired arrays scanned from either end, mirrored indices, adjacent
comparisons, tests of both neighbors, extremum selection and shrinking
intervals. Adjacent tests can compare
the bitwise AND, OR or XOR of consecutive elements with an integer constant.
Use `Contract.ForAll` to describe the processed range. For two arrays,
check both length bounds and the stopping condition. Include empty arrays, ties and aliases.
For a threshold or a comparison with the element's own index, state a
justified ordering condition with `Contract.ForAll`. Strictly increasing
integers make `a[i] > i` persist at later indices.
When the existing input conditions bound the length below the loop visit
limit, the prover can execute the scan directly and retain extra counters.
A failed inferred step or an unconfirmed loop state leaves the claim open.
During unrolling, before checking a window sum or before a quantified
retry for a suspected false return, the prover may try [short arrays](https://onurgumus.github.io/DotNetProve/topics/loops.html#short-array-counterexamples)
to find a false return. It can also check a failed inferred decrease
by looking for a repeated state from entry. For `repeats a loop state
without progress`, check the input, guard and every local written by
the loop. Replay skips these cases. A timeout or a failed inferred
measure alone leaves termination unresolved. The short search cannot
prove the claim or change its input domain. Check aliases and entry conditions.

For [nested searches over pairs](https://onurgumus.github.io/DotNetProve/topics/loops.html#nested-searches-over-pairs),
try optimized C# without loop markers when the inner loop compares each
`int[]` element with all earlier elements or with a second array and
returns early on a match. Describe the pairs independently with nested
`Contract.Exists` or `Contract.ForAll`. Check empty arrays, ties, and
shared inputs. Keep each inner witness within its own outer predicate.

For [minimum and maximum window sums](https://onurgumus.github.io/DotNetProve/topics/loops.html#minimum-and-maximum-window-sums),
try a read-only C# loop over an `int[]` with a fixed inner width of one
through eight and a `long` sum. Check the seed when the array is too
short. Otherwise use `Contract.ForAll` for the bound and `Contract.Exists`
for a window that attains it. Widen the first summand before adding.
Include ties, negative sums and a winner in the final window.

For [backward merge and sorted array compaction](https://onurgumus.github.io/DotNetProve/topics/loops.html#merging-and-compacting-sorted-arrays),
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

## Linked lists

For [mutable linked nodes](https://onurgumus.github.io/DotNetProve/topics/linked-lists.html#linked-node-identity-and-order),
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

For [reordered segments](https://onurgumus.github.io/DotNetProve/topics/linked-lists.html#reordering-chain-segments),
compose `Take`, `Skip`, `TakeLast`, `SkipLast`, `Reverse` and `Concat` on the
saved snapshot. Use nonnegative constant counts. Moving the last node to
the front gives `before.TakeLast(1).Concat(before.SkipLast(1))`. Check
two nodes for lost links and three for the direction of rotation. For a loop
reversing a suffix after two nodes, try
`before.Take(2).Concat(before.Skip(2).Reverse())`. Include a chain long
enough to exercise the final join. A direct recursive call needs a strict
suffix and a full permutation spec.

For [short prefixes and regularly spaced nodes](https://onurgumus.github.io/DotNetProve/topics/linked-lists.html#short-prefixes-and-regularly-spaced-nodes),
use `before.Take(3).Reverse().Concat(before.Skip(3))` for a three-node
prefix reversal. Include a fourth node to check the join. For odd
positions use `before.Where((_, i) => i % 2 == 0)` with `SameNodes`.
Check both odd and even lengths and the null tail. Snapshot indices
are mathematical. Keep the input length unrestricted when a counted
walk exceeds the analysis limit and report the skip.

For [adjacent exchange or stable grouping](https://onurgumus.github.io/DotNetProve/topics/linked-lists.html#adjacent-nodes-and-stable-groups),
compare with `SameNodes`. For exchange, use the same saved array for
indexed `Select` and the guarded partner index `i ^ 1`. For grouping,
save `Nodes(head).OrderBy(n => n.Key >= pivot).ToArray()` before the call.
Test ties, empty groups and an odd final node.

For [read-only node selection](https://onurgumus.github.io/DotNetProve/topics/linked-lists.html#selecting-a-node-by-position),
compare the returned reference with `nodes.ElementAtOrDefault(nodes.Count() / 2)`
for the later middle or use `(nodes.Count() - 1) / 2` for the earlier one.
Use a saved `Prove.Nodes` snapshot. Check null, a singleton and two distinct
nodes with equal values. Snapshot counts are mathematical lengths. Keep
claims about executable LINQ overflow separate.

For [linked-list cycle detection](https://onurgumus.github.io/DotNetProve/topics/linked-lists.html#detecting-cycles-in-linked-lists),
use `bool expected = !Prove.Acyclic(head, nameof(Node.Next));` and compare
the method result with `expected`. Keep cyclic inputs in scope by omitting
any acyclicity assumption. Check null, a self-loop, a prefix leading to a
cycle and a chain of distinct nodes with equal payloads. A repeated concrete
state can show nontermination. A failed induction leaves the claim open.

For [two chains with possible sharing](https://onurgumus.github.io/DotNetProve/topics/linked-lists.html#shared-tails-in-linked-lists),
assume acyclicity separately for each input on the same link. Keep identical
heads, disjoint lists and shared suffixes in the domain. For read-only queries
use `Prove.Nodes` with LINQ set operations and `ReferenceEqualityComparer.Instance`,
then `FirstOrDefault` or `LastOrDefault`. Compare references. A repeated state
can witness nontermination. A failed induction alone leaves the result open.

For [merging sorted chains](https://onurgumus.github.io/DotNetProve/topics/linked-lists.html#merging-sorted-linked-lists),
assume acyclicity on each input, `Prove.Disjoint(a, b)` only if justified,
then `Prove.Sorted` on each using the same signed integer field. Save
`Prove.Nodes(a).Concat(Prove.Nodes(b))` before the call. Check both
`Prove.Sorted` and `Prove.SameNodeSet` on the result. Include equal keys
and empty inputs. If sharing is allowed, check a shared singleton before
claiming the method terminates with a valid chain. For [direct recursion](https://onurgumus.github.io/DotNetProve/topics/linked-lists.html#recursive-calls-on-disjoint-chains),
use the same spec. Check that each call receives disjoint chains of smaller
total length. For [multiple calls](https://onurgumus.github.io/DotNetProve/topics/linked-lists.html#ownership-across-recursive-calls),
track the original nodes behind each result. Reusing an old head or
accessing links inside a result can leave the proof open. Report the
assumption of sufficient stack space.

For [linked-list sorting](https://onurgumus.github.io/DotNetProve/topics/linked-lists.html#sorting-a-linked-list),
assume acyclicity and keep unsorted inputs in scope. Save `Prove.Nodes`
before the call and check `Prove.Sorted` and `Prove.SameNodeSet` on its
result. Include duplicate keys and a descending pair. For insertion sort,
check a reversed comparison on `[1, 0]` and a lost prefix on `[0, 1]`.
The spec allows either order for ties. For merge sort, check the helper
as part of the caller proof. A part passed directly to the helper must
be provably a singleton. A failed helper induction alone leaves the
caller unresolved. Report stack and allocation assumptions.

## Trees

For [binary tree transformations](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#binary-tree-identity-and-mirroring),
use `Prove.IsTree` only when cycles and shared children are excluded.
Snapshot with `Prove.TreeNodes` before mutation. Use `Prove.Mirrored` to
check inversion at every node or `Prove.SameTree` for preservation. Include
a tree of depth three to expose a swap that only changes the root.

For [child permutations](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#rearranging-children-at-every-node),
name two to eight distinct child fields in `Prove.IsTree`. Snapshot
`Prove.TreeNodes` and pass the original source field for each output
slot to `Prove.PermutedChildren`. Test a sparse tree with a grandchild
to detect repeated visits through aliases. Report the assumption of
sufficient call stack.

For [array or list children](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#trees-with-array-or-list-children),
use `Prove.IsTree(root, nameof(Node.Children))` only when every node has
a non-null collection and non-null children have unique paths. Snapshot
`Prove.TreeNodes` before the call and check `Mirrored` or `SameTree`.
Include null slots, a child with two distinct leaves and an empty root.
Report the stack assumption and any unresolved traversal step.

For [indexed child edits](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#editing-child-collections),
use `ChildInserted`, `ChildRemoved`, `ChildReplaced` or
`ChildRemovedAtEveryNode` with a `TreeNodes` snapshot. For insertion or
replacement, check that `IsTree` on both inputs and `DisjointTrees` are
justified, including separate mutable lists. Keep invalid positions in
scope unless the caller guarantees a valid slot. Include insertion at
the end and a missing slot at the parent that exists in a descendant.
For `NoOverflow`, check slot zero with any unsigned index arithmetic.
Restoring the final index can hide an intermediate wrap.
Report the assumptions of successful growth and sufficient stack.

For [subtree moves](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#moving-a-subtree),
use `IsForest`, snapshot both parents with `ForestNodes` and check
`ChildMoved`. Confirm that every node owns its list. Test reordering
within one parent using the index after removal, and a move under a
grandchild that must leave both lists unchanged. Only assume
`DisjointTrees` or `CanMoveChild` when guaranteed by callers. Report
unresolved search induction, stack and growth assumptions.

For [preorder flattening](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#flattening-a-tree-in-preorder),
save a root-first recursive traversal before the call. Check every node
by identity, every null left link and the final null tail. Include a
left child with its own right child. Report the stack and allocation
assumptions. An unrecognized iterator leaves the check open.

For [binary search tree validation](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#strict-in-order-tree-keys),
assume only `Prove.IsTree`. Compare the validation result with
`Prove.StrictlyIncreasingInOrder(root, nameof(Node.Key))`. Include invalid
trees, a duplicate, a grandchild that violates an ancestor bound and
both integer extremes. The recursive check assumes sufficient stack.
A failed induction about the helper leaves the claim open.

For [read-only tree aggregates](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#read-only-tree-aggregates),
assume only `IsTree` on two links. Save `TreeKeys` for a signed threshold
comparison with `All` or `Any`, or use `DefaultIfEmpty` before `Min` or
`Max`. To count nodes including duplicate keys, use a recursive preorder
iterator with `LongCount` and an inline predicate on the current links.
Check the empty case and one-sided trees. Recursive calls must descend
and preserve the threshold. Report stack and allocation assumptions.
A failed induction without a concrete tree leaves the claim open.

For [membership in an unordered tree](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#searching-an-unordered-tree),
assume only `IsTree`. Compare the read-only query with `TreeKeys` membership
computed before the call. Direct recursive calls must keep the key and
descend to a child. Include duplicates, a match in the second subtree and
an out-of-order child. Report the stack assumption.

For [rotations that preserve ordered keys](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#preserving-keys-during-a-rotation),
assume `IsTree` and strictly increasing keys on a nullable root. Save
`TreeKeys` before the call. Check strict order and compare the unchanged
snapshot with the returned root's keys using `SetEquals`. Include a
nonempty middle subtree. This verifies key preservation. A particular
new root or balance condition needs a separate check.

For [binary search tree search and insertion](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#searching-and-inserting-keys),
assume `IsTree` and strictly increasing in-order keys. Take `TreeKeys`
before the call. For a read-only search loop, compare the answer with
`Contains(key)` on the snapshot. For recursive insertion, call `Add(key)`
on the snapshot before the call and check strict order and `SetEquals`
on the result. Include duplicate requests and empty inputs. Report the
stack and allocation assumptions for insertion.

For [binary search tree deletion](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#removing-a-key-from-a-binary-search-tree),
assume a tree with strictly increasing in-order keys. Snapshot `Prove.TreeKeys`
before mutation and call `Remove(key)` on that snapshot. Check both strict
ordering and set equality on the returned tree. Include absent keys and
roots with two children. A set alone hides duplicate replacements. When
both children change, check that their results stay separate. Report the
assumption of sufficient call stack.

## Tries and grids

For [array-backed C# tries](https://onurgumus.github.io/DotNetProve/topics/prefix-sets-and-grids.html#prefix-sets),
use `Prove.PrefixSet<T>` alone in a parameterless static void spec. Name
insertion, exact search and prefix search in that order. State the inclusive
alphabet and maximum length. This checks nonempty keys over sequential
histories from a fresh instance. Test a proper prefix before insertion
and check that inserting it preserves a longer word. Inspect the history
verdict separately from constructor initialization. The marker throws at runtime.

For [connected components](https://onurgumus.github.io/DotNetProve/topics/prefix-sets-and-grids.html#counting-connected-components),
start a single-input C# spec with `Prove.Assume(Prove.BinaryGrid(grid, maxRows, maxColumns))`.
Use justified dimension limits and compare the optimized traversal with
`Prove.Components4(grid, '1')` or `'0'` as appropriate. Query the expected
count before the traversal. Check diagonal contact and duplicate visits.
For flat visited storage use `new bool[rows * cols]` with the same
`row * cols + column` indexing for every read and write.
Grid markers throw at runtime. A skipped traversal or failed induction
leaves the count unresolved.
