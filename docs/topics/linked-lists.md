# Prove linked list algorithms

You wrote a method that reverses a linked list, and it passes your tests. Does
it keep every node for a list of any length? Comparing values can't settle
that. On the list `5 → 5`, a method could replace a node with a new one that
also holds 5, and the values would still look right.

This page shows how to write specs that follow the nodes themselves. It covers:

- [reversing a list](#linked-node-identity-and-order), and
  [moving parts of it around](#reordering-chain-segments)
- [reversing a prefix or keeping every other node](#short-prefixes-and-regularly-spaced-nodes)
- [exchanging adjacent nodes and grouping by key](#adjacent-nodes-and-stable-groups)
- [copying values in order](#copying-values-in-order)
- [finding a node by position](#selecting-a-node-by-position), such as the middle
- [detecting a cycle](#detecting-cycles-in-linked-lists)
- [finding where two lists join](#shared-tails-in-linked-lists)
- [merging](#merging-sorted-linked-lists) and [sorting](#sorting-a-linked-list)

Start with the next two sections and the reversal example. After that, go to
the algorithm you need. The exact code shapes the prover accepts are in the
[linked structure reference](../reference/linked-structures.md).

## Set up and run an example

Your list class and your algorithm stay as they are. The spec is a separate
method or function that uses markers such as `Prove.Nodes`. A marker is a call that only
the prover understands.

- In C#, copy [Prove.cs](../../annotations/Prove.cs) into the project. In F#,
  [Prove.fs](../../annotations/Prove.fs) includes `Acyclic`, `Nodes` and `SameNodes`.
  For `Disjoint`, `Sorted` and `SameNodeSet`, use the [shared markers](#share-markers-between-projects).
- F# snippets use `open System.Linq` and nullable node classes with mutable links,
  as in [Solution.fs](../../examples/algorithms/ReverseList/Solution.fs).
  Place member excerpts inside `type Solution()`. The commands run the C# projects.
  Compiler output can differ, so check the verdict for your language.

The F# reversal checks prove with both native integer widths. With
DotNetProve 0.1.27, the F# examples for the middle node, cycles, shared
tails, sorted merge and merge sort compile but the prover skips those
checks. Their F# proofs remain open. The results shown for those algorithms
come from the C# projects.
- Use an optimized build, such as Release.
- Don't call the specs from your program or tests. The node markers throw if
  they run.

The repository has a small project for most algorithms on this page. To check
the list reversal, get Z3 and the source as described in
[Run from source](../cli.md#run-from-source), then run these commands from the
repository root:

```sh
dotnet build examples/algorithms/ReverseList -c Proof
dotnet run -c Release --project src/DotNetProve -- \
  examples/algorithms/ReverseList/bin/Proof/net10.0/ReverseList.dll --widths 32,64
```

`-c Proof` selects a build configuration of these example projects. It is
optimized and includes the specs. `--widths 32,64` repeats the check for 32-bit
and 64-bit processes, so you get two lines. Times will vary.

```text
ok   ReversesNodes (nint 32): proved [553 ms]
ok   ReversesNodes (nint 64): proved [559 ms]
```

### Share markers between projects

To use a marker declared only in [Prove.cs](../../annotations/Prove.cs) from F#,
put that file in a C# class library. The annotations are internal. Give your
F# proof assembly access by adding this item inside the library's project file.
Replace `Specs` with your F# assembly name.

```xml
<ItemGroup>
  <InternalsVisibleTo Include="Specs" />
</ItemGroup>
```

Reference the library from the F# project. Use one set of annotations, so
omit `Prove.fs` in that project. Build both in Release and keep the library
beside the proof DLL. Sharing a marker makes the call available to the compiler.
The prover still has to recognize the compiled algorithm. If it skips a check,
the claim remains open.

## The markers in plain words

A **chain** is the series of nodes you get by starting at a head and following
one field, such as `next`, until you reach null. A null head is a chain with no
nodes.

A node's **identity** is which object it is, whatever value it holds. Two nodes
that both store 5 have different identities. In C#, `ReferenceEquals` compares
identities.

The examples in this table use the chain `1 → 2 → 3`, with `head` at node 1:

| Marker | What it means | On `1 → 2 → 3` |
| --- | --- | --- |
| `Prove.Acyclic(head, nameof(ListNode.next))` | Following `next` reaches null and never visits a node twice. | True. It would be false if node 3 pointed back to node 1. |
| `Prove.Nodes(head)` | A snapshot: the nodes on the chain, in order, at the moment of this call. Later changes to the links don't affect it. | Node 1, node 2, node 3. |
| `Prove.SameNodes(result, expected)` | The chain at `result` visits exactly the expected nodes, in that order, and then reaches null. | True for `head` and its own snapshot. Compared with the reversed snapshot, it is true only for `3 → 2 → 1`. |
| `Prove.SameNodeSet(result, expected)` | Like `SameNodes`, but the nodes can come in any order. Each one appears exactly once. | True for `2 → 3 → 1`. False for `2 → 3`, which lost node 1. |
| `Prove.Sorted(head, nameof(ListNode.val))` | The chain reaches null and the named `int` field never goes down. Equal neighbours are fine. | True. It would be false for `1 → 3 → 2`. |
| `Prove.Disjoint(a, b)` | The two chains have no node in common. Either can be empty. | True for a second list with its own nodes. False if the second list ends in node 3. |

You can use LINQ on a snapshot to describe the order you expect. For example,
`Prove.Nodes(head).Reverse()` is node 3, node 2, node 1.

`Acyclic` has two uses. Inside `Prove.Assume`, it limits the check to lists
that end. On its own, it is a true-or-false answer that you can compare with
your method's answer, as in [cycle detection](#detecting-cycles-in-linked-lists).

## Linked node identity and order

Here is an ordinary reversal, from the
[ReverseList example](../../examples/algorithms/ReverseList/Solution.cs):

```csharp
    public ListNode? ReverseList(ListNode? head)
    {
        ListNode? prev = null;
        while (head != null)
        {
            var next = head.next;
            head.next = prev;
            prev = head;
            head = next;
        }
        return prev;
    }
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the node types and operations from this section"
    /// Save the unread suffix before turning the current link around.
    member _.ReverseList(head: ListNode) =
        let mutable current = head
        let mutable previous: ListNode = null
        while not (obj.ReferenceEquals(current, null)) do
            let next = current.next
            current.next <- previous
            previous <- current
            current <- next
        previous
```

The spec saves the original nodes, calls the method and compares the result
with the saved nodes in reverse order:

```csharp
[Prove, NoThrow]
static bool ReversesNodes(ListNode? head)
{
    Prove.Assume(Prove.Acyclic(head, nameof(ListNode.next)));
    var before = Prove.Nodes(head);
    var result = new Solution().ReverseList(head);
    return Prove.SameNodes(result, before.Reverse());
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the node types and operations from this section"
open System.Linq

/// Reversing the snapshot checks identity and order, including an empty chain.
[<Prove; NoThrow>]
let ReversesNodes (head: ListNode) =
    Prove.Assume(Prove.Acyclic(head, nameof head.next))
    let before = Prove.Nodes(head)
    let result = Solution().ReverseList(head)
    Prove.SameNodes(result, before.Reverse())
```

Line by line:

1. `Assume` limits the inputs to chains that reach null without visiting a node
   twice. A null `head` is allowed: it is the empty chain.
2. `Nodes` saves the identities before the method changes any links.
3. `SameNodes` checks the head that comes back, the node after each expected
   node, and the null at the end.

`[NoThrow]` on the spec also checks that no
[exception can escape](exceptions.md#checking-for-exceptions), such as one from
following a null link.

Take `1 → 2 → 3`. The snapshot is nodes 1, 2, 3, so the result must start at
node 3, continue to node 2 and node 1, and then end. If a node were dropped,
repeated or replaced by another, the check would fail even if all the values
were equal.

For a method that should leave the list as it was, compare with `before`. For
one that returns the tail, compare with `before.Skip(1)`.

`SameNodes` looks only at the chain you return. The
[supported operations](../reference/linked-structures.md#linked-node-transformations) leave
all payloads unchanged. A payload is the data in a node, such as `val`.

### Take the snapshot before the call

You can also save the expected order before calling the implementation.
This version checks the same property:

```csharp
[Prove, NoThrow]
static bool ReversesNodes(ListNode? head)
{
    Prove.Assume(Prove.Acyclic(head, nameof(ListNode.next)));
    var expected = Prove.Nodes(head).Reverse();
    return Prove.SameNodes(new Solution().ReverseList(head), expected);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the node types and operations from this section"
[<Prove; NoThrow>]
let ReversesNodes (head: ListNode) =
    Prove.Assume(Prove.Acyclic(head, nameof head.next))
    let expected = Prove.Nodes(head).Reverse()
    Prove.SameNodes(Solution().ReverseList(head), expected)
```

What matters is when `Nodes` runs. For a chain `A → B → null`, a successful
reversal leaves `A` pointing to null. A new snapshot of `head` at that point
would contain only `A`. DotNetProve skips a spec that takes this snapshot after
the call:

```text
take node snapshots before the transformation
```

`Reverse` can come before or after the call, because it only rearranges a
snapshot you already saved. See the
[equivalent specs and negative tests](../../tests/csharp/NodeExpressions.cs).

### See a reversal fail

A common mistake is to overwrite a link and then read it. This method is in the
[test project](../../tests/csharp/NodeChains.cs), where the link field is named
`Rest`:

```csharp
    public static CellNode? LoseRest(CellNode? p)
    {
        CellNode? prev = null;
        while (p != null)
        {
            p.Rest = prev;
            prev = p;
            p = p.Rest;
        }
        return prev;
    }
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the node types and operations from this section"
let loseRest (head: CellNode) =
    let mutable p = head
    let mutable prev: CellNode = null
    while not (obj.ReferenceEquals(p, null)) do
        p.Rest <- prev
        prev <- p
        p <- p.Rest
    prev
```

It works for a list with one node. On `1 → 2`:

1. `p` is node 1. The first assignment sets its `Rest` to null.
2. `p = p.Rest` reads the link that was just overwritten, so `p` becomes null.
3. The loop ends and returns node 1. The expected head is node 2.

The report gives the length of a list that shows it:

```text
chain of length 2: wrong result head at NodeOperations::LoseRest IL_0019
```

`IL_0019` is a position in the compiled method.

If the message starts with `skipped` instead, the prover hasn't found a failing
list and hasn't proved the claim. It is still open. Many skips on this page say
`node induction`, which the next section explains.

### How the proof covers every length

You can skip this section if you only want to write specs.

The prover works in two ways:

- **Short lists.** It runs the method's logic on a few small inputs. That can
  expose a null dereference or a wrong link. Passing these examples never
  establishes correctness.
- **All lists.** The proof uses a list length and a node position that stand
  for every possible value. These are called symbolic values. It then uses
  **induction**: show that a fact holds at the start, and that one more step
  can't break it. The fact is then true after any number of steps.

A fact that stays true on every pass through a loop is called an **invariant**.
You don't write one here. The prover works it out.

For a reversal loop, the invariant splits the input at position k. The first k
nodes point backwards and the rest still point forwards. On `1 → 2 → 3` with
k = 1, node 1 already points to null, and `2 → 3` is untouched. The prover:

1. runs the actual compiled pointer operations, and asks Z3 to check that the
   invariant holds on entry
2. checks that it still holds after a step, for an arbitrary node
3. checks that n − k goes down on every pass, where n is the length, so the
   loop must end
4. compares the state at the exit with the snapshot

For a recursive implementation, the prover may assume that a recursive call is
correct only if it receives a strictly shorter suffix, meaning the end part of
the same list. Earlier nodes are outside that call's reach.

To keep track of nodes, the prover numbers them 1 through n in input order and
uses zero for null. It treats the link field as a table from each node's number
to the number of the next node. After `p.next = q`, a read through any alias of
`p` sees `q`. An alias is another variable that refers to the same object. Every
other node keeps its earlier link.

If the induction check fails and no short list shows a bug, the claim is left
open. See [examples and faulty variants](../../tests/csharp/NodeChains.cs).

### Copying values in order

Suppose a method copies values from a linked list into an array and then
calculates a result. To check the whole method, start the spec with an
arbitrary array of input values. Build a list by prepending the values
from right to left. This represents every finite list in the input domain,
even when several nodes hold the same value.

In [the F# proof](../../examples/algorithms/PairSum/Proof.fs), the line
`let best = Solution().PairSum(chain values)` calls the public method.

For `[|5; 4; 2; 3|]`, the builder makes `5 → 4 → 2 → 3`. After two appends,
the buffer holds `[5; 4]` and the cursor points to 2. The verifier checks
the same relationship for any number of completed appends. The next step
must copy exactly one value and advance one position. The loop must stop
when the array is complete. Then the verifier checks the calculation on
a fresh copy against the original input.

See the [C# proof](../../examples/algorithms/PairSum/Proof.cs) and the
[supported copy loops](../reference/linked-structures.md#copying-chain-values).
Use a node snapshot instead when the result must preserve object identities.

### Reordering chain segments

Suppose a method moves the last node to the front, so `A → B → C` becomes
`C → A → B`. This one is from the [segment tests](../../tests/csharp/ChainSegments.cs):

```csharp
    static CellNode? MoveToFront(CellNode? head)
    {
        if (head?.Rest == null) return head;
        var prev = head;
        while (prev.Rest!.Rest != null) prev = prev.Rest;
        var last = prev.Rest;
        prev.Rest = null;
        last.Rest = head;
        return last;
    }
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the node types and operations from this section"
let moveToFront (head: CellNode) =
    if obj.ReferenceEquals(head, null) || obj.ReferenceEquals(head.Rest, null) then head
    else
        let mutable prev = head
        while not (obj.ReferenceEquals(prev.Rest.Rest, null)) do
            prev <- prev.Rest
        let last = prev.Rest
        prev.Rest <- null
        last.Rest <- head
        last
```

To describe the result, split the snapshot just before its last node and join
the two parts in the new order:

```csharp
[Prove, NoThrow]
static bool JoinTailAndPrefix(CellNode? head)
{
    Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
    var old = Prove.Nodes(head);
    return Prove.SameNodes(MoveToFront(head), old.TakeLast(1).Concat(old.SkipLast(1)));
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the node types and operations from this section"
[<Prove; NoThrow>]
let JoinTailAndPrefix (head: CellNode) =
    Prove.Assume(Prove.Acyclic(head, nameof head.Rest))
    let old = Prove.Nodes(head)
    Prove.SameNodes(moveToFront head, old.TakeLast(1).Concat(old.SkipLast(1)))
```

For A, B, C, `TakeLast(1)` is C and `SkipLast(1)` is A, B. Joined, they give
C, A, B. The spec also covers an empty list and a list with one node.

A cut can also depend on the length of the original snapshot. For
[deleting the middle node](../leetcode/proof-steps.md#delete-the-middle-node-of-a-linked-list),
set `m = old.Count() / 2`. The sequence
`old.Take(m).Concat(old.Skip(m).Skip(1))` removes just the node at index
`m`. On A, B, C, D this gives A, B, D.

Would the rotation spec notice a method that moves the **first** node to the **back**?
On two nodes, both methods turn A, B into B, A, so a two-node example can't tell
them apart. On three nodes, moving the first node to the back gives B, C, A
instead of C, A, B, and the check fails:

```text
chain of length 3: wrong node identity or order
```

The proof doesn't need a maximum list length:

- **With a loop**, such as the one above that tests `prev.Rest!.Rest != null`,
  the prover checks that at least two nodes remain starting at `prev` each time
  the test runs. Without that, `prev.Rest!` could be null. It then checks the
  final link writes against the node expected after an arbitrary input node.
- **With recursion**, you can use the same spec. Each call must receive a
  strictly shorter suffix. The prover applies the requested order to that suffix
  and keeps earlier links unchanged until the caller edits them.

A loop can also reverse a suffix while keeping the first few nodes in place.
For example, keeping the first two nodes turns A, B, C, D into A, B, D, C.
The [suffix tests](../../tests/csharp/NodeInduction.cs) specify the result
with `nodes.Take(2).Concat(nodes.Skip(2).Reverse())` on the original snapshot.
This includes chains of length zero, one and two.

The cursor at loop entry determines where reversal starts. At each step
the prover checks that the processed suffix nodes link back toward the
first one, that the first one points to null, and that all other links
are unchanged. After the loop it checks the assignment joining the
retained prefix to the reversed part. Omitting that assignment can
lose nodes even when the loop itself is correct.

See [more implementations and negative tests](../../tests/csharp/ChainSegments.cs).

### Short prefixes and regularly spaced nodes

Reversing just the first three nodes turns A → B → C → D into C → B → A → D.
A three-node test can catch a method that stops after two nodes. To catch
a missing link from A to D, include a fourth node.

```csharp
[Prove, NoThrow]
public static bool CheckReverseThree(Link? h)
{
    Prove.Assume(Prove.Acyclic(h, nameof(Link.Next)));
    var old = Prove.Nodes(h);
    return Prove.SameNodes(ReverseThree(h), old.Take(3).Reverse().Concat(old.Skip(3)));
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the node types and operations from this section"
[<Prove; NoThrow>]
let CheckReverseThree (h: Link) =
    Prove.Assume(Prove.Acyclic(h, nameof h.Next))
    let old = Prove.Nodes(h)
    Prove.SameNodes(reverseThree h, old.Take(3).Reverse().Concat(old.Skip(3)))
```

The prover follows the short counter loop with an arbitrary input length.
It checks the guard on each pass, so empty lists and lists shorter than
three are included. It also checks the links in the remaining suffix.

Keeping every other node turns the same input into A → C. In an indexed
`Where`, the first node has index zero. The odd **positions** therefore
correspond to even **indices**.

```csharp
[Prove, NoThrow]
public static bool CheckOddPositions(Link? h)
{
    Prove.Assume(Prove.Acyclic(h, nameof(Link.Next)));
    var old = Prove.Nodes(h);
    return Prove.SameNodes(OddPositions(h), old.Where((_, i) => i % 2 == 0));
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the node types and operations from this section"
[<Prove; NoThrow>]
let CheckOddPositions (h: Link) =
    Prove.Assume(Prove.Acyclic(h, nameof h.Next))
    let old = Prove.Nodes(h)
    Prove.SameNodes(oddPositions h, old.Where(fun _ i -> i % 2 = 0))
```

Here the loop can run arbitrarily many times. The prover checks that
each retained node before the cursor already points to its final successor.
The unread suffix still has its original links. Each iteration must
advance the cursor by the specified number of positions and preserve
these facts. At the end the last retained node must point to null.

See the [implementations](../../examples/algorithms/Transfer/Algorithms.cs),
[tests with other counts and offsets](../../tests/node-traversal/ChainWalks.cs)
and [supported loop forms](../reference/linked-structures.md#supported-implementations).

To [group odd positions before even ones](../leetcode/proof-steps.md#odd-even-linked-list),
take both filters from the original snapshot. If the input is A, B, C, D,
then `odd.Concat(even)` describes A, C, B, D. Following links from the
returned head checks the join from C to B as well as the order within
each group.

### Selecting a node by position

Some methods only read the list and return one of its nodes. This one finds the
middle with two cursors, meaning variables that walk along the list. `fast`
moves two links for each link `slow` moves:

```csharp
    static CellNode? Middle(CellNode? head)
    {
        var slow = head;
        var fast = head;
        while (fast?.Rest != null)
        {
            slow = slow!.Rest;
            fast = fast.Rest.Rest;
        }
        return slow;
    }
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the node types and operations from this section"
let middle (head: CellNode) =
    let mutable slow = head
    let mutable fast = head
    while not (obj.ReferenceEquals(fast, null)) && not (obj.ReferenceEquals(fast.Rest, null)) do
        slow <- slow.Rest
        fast <- fast.Rest.Rest
    slow
```

A list with an even number of nodes has two middle nodes. This spec asks for
the second one. It compares the returned reference with a node in the snapshot:

```csharp
[Prove, NoThrow]
static bool LaterMiddle(CellNode? head)
{
    Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
    var nodes = Prove.Nodes(head);
    return Middle(head) == nodes.ElementAtOrDefault(nodes.Count() / 2);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the node types and operations from this section"
[<Prove; NoThrow>]
let LaterMiddle (head: CellNode) =
    Prove.Assume(Prove.Acyclic(head, nameof head.Rest))
    let nodes = Prove.Nodes(head)
    obj.ReferenceEquals(middle head, nodes.ElementAtOrDefault(nodes.Count() / 2))
```

The index starts at zero, and an empty input returns null. For `A → B` the count
is 2, so the index is 1 and the expected node is B, even if A and B store the
same value. To select A on this input, use `(nodes.Count() - 1) / 2` for the
earlier middle.

On a proof snapshot, `Count()` means the mathematical length, which has no upper
limit. This rule doesn't apply to LINQ calls that your program executes on
ordinary collections.

A wrong starting point is a typical bug. If `fast` starts one node ahead, then
on `A → B` it starts at B, the loop never runs, and the method returns A. The
report says `chain of length 2: wrong node identity`.

For the usual two-cursor loop, the prover works out that after t steps `slow`
has followed t links and `fast` has followed 2t. It checks those distances
against the compiled loop, including safe field reads, progress and every exit.
When the loop stops with zero or one node left at `fast`, the list length is 2t
or 2t + 1. Both give the slow cursor's index t.

See [other strides and snapshot queries](../../tests/csharp/ChainLookups.cs), where
a stride is the number of links a cursor moves at a time, and the
[supported index expressions](../reference/linked-structures.md#indexed-queries-on-one-chain).

## Adjacent nodes and stable groups

On `A → B → C → D → E`, exchanging neighbors should give
`B → A → D → C → E`. At index `i`, flipping the low bit with `i ^ 1`
selects the other member of the pair. Keep the original node when the
partner would be past the end. A method that exchanges only the first
pair fails on four nodes.

For a stable partition, label each node by whether its key is at least
the pivot. LINQ's stable `OrderBy` places false before true and keeps
the original order within each group. Take this snapshot before the
method can change any links.

```csharp
[Prove, NoThrow]
static bool CheckSwapPairs(Link? head)
{
    Prove.Assume(Prove.Acyclic(head, nameof(Link.Next)));
    var before = Prove.Nodes(head).ToArray();
    var result = SwapPairs(head);
    return Prove.SameNodes(result, before.Select((node, i) =>
        (i ^ 1) < before.Length ? before[i ^ 1] : node));
}

[Prove, NoThrow]
static bool CheckPartition(Link? head, int pivot)
{
    Prove.Assume(Prove.Acyclic(head, nameof(Link.Next)));
    var expected = Prove.Nodes(head).OrderBy(n => n.Key >= pivot).ToArray();
    return Prove.SameNodes(Partition(head, pivot), expected);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the node types and operations from this section"
[<Prove; NoThrow>]
let checkSwapPairs (head: Link) =
    Prove.Assume(Prove.Acyclic(head, nameof head.Next))
    let before = Prove.Nodes(head).ToArray()
    let result = swapPairs head
    Prove.SameNodes(result, before.Select(fun node i ->
        if (i ^^^ 1) < before.Length then before[i ^^^ 1] else node))

[<Prove; NoThrow>]
let checkPartition (head: Link) pivot =
    Prove.Assume(Prove.Acyclic(head, nameof head.Next))
    let expected = Prove.Nodes(head).OrderBy(fun n -> n.Key >= pivot).ToArray()
    Prove.SameNodes(partition head pivot, expected)
```

The [implementations](../../examples/algorithms/Validation/Algorithms.cs)
use different proof arguments. A recursive exchange must act on a
strict suffix. Its result fixes every link in that suffix. A grouping
loop must consume exactly one input node and append it to the appropriate
output tail at each step. The prover checks the final join and the null
end of the result, including when either group is empty.

The snapshots describe mathematical sequences of node identities.
The proof assumes sufficient stack and successful allocation. It
doesn't establish that a runtime LINQ array of arbitrary length can
be allocated. See the [supported projections](../reference/linked-structures.md#captured-node-selectors)
and [additional checks](../../tests/csharp/NodeSelections.cs).

## Detecting cycles in linked lists

A list has a cycle when a node's link leads back to an earlier node, or to the
node itself, so the list never ends. Here is the usual detector, from the
[LinkCycle example](../../examples/algorithms/LinkCycle/Solution.cs):

```csharp
    public bool HasCycle(ListNode? head)
    {
        var slow = head;
        var fast = head;
        while (fast != null && fast.next != null)
        {
            slow = slow!.next;
            fast = fast.next.next;
            if (slow == fast)
                return true;
        }
        return false;
    }
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the node types and operations from this section"
    member _.HasCycle(head: ListNode) =
        let mutable slow = head
        let mutable fast = head
        let mutable found = false
        while not found && not (obj.ReferenceEquals(fast, null)) &&
              not (obj.ReferenceEquals(fast.next, null)) do
            slow <- slow.next
            fast <- fast.next.next
            found <- obj.ReferenceEquals(slow, fast)
        found
```

The spec uses `Prove.Acyclic` as the right answer to compare with. Don't wrap it
in `Prove.Assume` here, because that would exclude every list with a cycle.

```csharp
[Prove, NoThrow]
static bool DetectsCycles(ListNode? head)
{
    bool expected = !Prove.Acyclic(head, nameof(ListNode.next));
    return new Solution().HasCycle(head) == expected;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the node types and operations from this section"
[<Prove; NoThrow>]
let DetectsCycles (head: ListNode) =
    let expected = not (Prove.Acyclic(head, nameof head.next))
    Solution().HasCycle(head) = expected
```

The proof includes null, lists that end, a node that points to itself, and any
finite number of nodes leading up to a cycle. Those leading nodes are called the
**prefix**. Only identities matter: different nodes with equal payloads don't
make a cycle.

### Why the two cursors must meet

Take the prefix node 1 and a cycle of two nodes: `1 → 2 → 3 → 2 → …`

| After | `slow` is at | `fast` is at |
| --- | --- | --- |
| 1 step | 2 | 3 |
| 2 steps | 3 | 3 |

They meet, and the method returns true. The general argument is the same. A walk
that follows one link per node through finitely many nodes either reaches null
or comes back to an earlier node:

- **On a list of length n**, the node at distance d from the head is null once d
  reaches n.
- **On a cycle**, two distances past the prefix lead to the same node whenever
  they differ by a multiple of the cycle length.

Suppose the cursors start at the head and move one and two links before each
comparison. Choose a multiple M of the cycle length that is larger than the
prefix. In the example the cycle length is 2 and the prefix is 1, so M can be 2.
If the walk gets to the Mth comparison, the distances are M and 2M. Both are on
the cycle and they identify the same node, so the loop must have returned by
then.

### What the prover checks

It uses short runs to guess the cursor distances and a number of steps by which
the loop must stop. For arbitrary lengths, it executes the compiled branches,
reads and returns. It checks null safety, cursor movement, progress and the
Boolean answer.

At the proposed limit, it reduces the distance of each cursor by a multiple of
the cycle length. It represents the nodes on the cycle with an arbitrary
function from distance to node. The real cycle is one such function, but the
prover may also consider runs that can't happen. That is why a failed induction
alone leaves the proof unresolved.

A loop that never ends can still be shown to be wrong. If a read-only walk on a
concrete list returns to a state it was already in, it will repeat forever. The
message gives the prefix and cycle length:

```text
prefix 0, cycle length 1: repeats a loop state without terminating
```

See [walk variants and faulty cases](../../tests/csharp/PointerWalks.cs)
and the [supported predicates](../reference/linked-structures.md#read-only-walks-with-possible-cycles).

## Shared tails in linked lists

Two lists can join and share the rest of their nodes. Here list `a` is
`1 → 2 → 4 → 5` and list `b` is `3 → 4 → 5`, where 4 and 5 are the same objects
in both. Which node is the first one they share?

This method answers with two cursors. When a cursor reaches the end of one list,
it continues at the head of the other. It is from the
[SharedChains example](../../examples/algorithms/SharedChains/Solution.cs):

```csharp
    public ListNode? GetIntersectionNode(ListNode? a, ListNode? b)
    {
        var p = a;
        var q = b;

        while (p != q)
        {
            p = p == null ? b : p.next;
            q = q == null ? a : q.next;
        }

        return p;
    }
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the node types and operations from this section"
    member _.GetIntersectionNode(a: ListNode, b: ListNode) =
        let mutable p = a
        let mutable q = b
        while not (obj.ReferenceEquals(p, q)) do
            p <- if obj.ReferenceEquals(p, null) then b else p.next
            q <- if obj.ReferenceEquals(q, null) then a else q.next
        p
```

In the example, `p` visits 1, 2, 4, 5, null, 3, 4 and `q` visits 3, 4, 5, null,
1, 2, 4. They are both at node 4 after six steps.

In the spec, assume that each list ends. Then describe the expected node with
LINQ, comparing nodes by reference. `Intersect` keeps the nodes of `a` that are
also in `b`, in the order of `a`. The first of those is the answer, or null if
there are none.

```csharp
[Prove, NoThrow]
static bool FirstSharedNode(ListNode? a, ListNode? b)
{
    Prove.Assume(Prove.Acyclic(a, nameof(ListNode.next)));
    Prove.Assume(Prove.Acyclic(b, nameof(ListNode.next)));
    var expected = Prove.Nodes(a)
        .Intersect<ListNode>(Prove.Nodes(b), ReferenceEqualityComparer.Instance)
        .FirstOrDefault();
    return ReferenceEquals(new Solution().GetIntersectionNode(a, b), expected);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the node types and operations from this section"
[<Prove; NoThrow>]
let FirstSharedNode (a: ListNode) (b: ListNode) =
    Prove.Assume(Prove.Acyclic(a, nameof a.next))
    Prove.Assume(Prove.Acyclic(b, nameof b.next))
    let expected =
        Prove.Nodes(a).Intersect(Prove.Nodes(b), HashIdentity.Reference).FirstOrDefault()
    obj.ReferenceEquals(Solution().GetIntersectionNode(a, b), expected)
```

The proof covers these cases:

- either head is null, or both heads are the same node
- the lists share nothing
- one head is inside the other list
- the lists have unequal lengths and meet later
- all the node values are equal

The prover also checks that the method only reads. The original links and
payloads stay untouched.

### How the prover models two lists

Once two lists meet, each later node has the same successor in both. The prover
therefore needs just three parts: the nodes only in `a`, the nodes only in `b`,
and one shared end. The three lengths are independent and can be zero or more.
The LINQ query picks nodes from these parts in list order.

For a loop, short runs suggest which input head a cursor can return to after
reaching null. The prover then writes each cursor's position as a function of
the iteration number, and proposes a stopping time from the lengths of the
parts. Z3 checks the start and the actual compiled loop step for arbitrary
lengths. Every running iteration must be below the proposed limit, and the
returned node must be correct at every possible exit up to it. The short runs
can find bugs but can't establish a proof.

For an example of a bug, take heads X and Y where Y points to X and X points to
null. If both cursors restart at X, the pair goes from (X, Y) to (null, X)
to (X, null) and back to (null, X). The prover reports a repeated state:

```text
private lengths 0, 1, shared length 1: repeats a loop state without terminating
```

"Private lengths 0, 1" means that `a` has no nodes of its own and `b` has one.

See the [positive and negative examples](../../tests/csharp/SharedChains.cs)
and [supported queries](../reference/linked-structures.md#read-only-queries-on-two-chains).

## Merging sorted linked lists

An in-place merge takes two sorted lists and relinks their nodes into one sorted
list. For `1 → 4` and `2 → 3`, the result is `1 → 2 → 3 → 4`, built from the same
four nodes. This version is from the
[MergeLinks example](../../examples/algorithms/MergeLinks/Solution.cs):

```csharp
    public ListNode? MergeTwoLists(ListNode? list1, ListNode? list2)
    {
        var dummy = new ListNode();
        var tail = dummy;
        while (list1 != null && list2 != null)
        {
            if (list1.val <= list2.val)
            {
                tail.next = list1;
                list1 = list1.next;
            }
            else
            {
                tail.next = list2;
                list2 = list2.next;
            }
            tail = tail.next;
        }
        tail.next = list1 ?? list2;
        return dummy.next;
    }
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the node types and operations from this section"
    member _.MergeTwoLists(list1: ListNode, list2: ListNode) =
        let dummy = ListNode(0)
        let mutable tail = dummy
        let mutable a = list1
        let mutable b = list2
        while not (obj.ReferenceEquals(a, null)) && not (obj.ReferenceEquals(b, null)) do
            if a.``val`` <= b.``val`` then
                tail.next <- a
                a <- a.next
            else
                tail.next <- b
                b <- b.next
            tail <- tail.next
        tail.next <- if obj.ReferenceEquals(a, null) then b else a
        dummy.next
```

The dummy node is a placeholder at the front, so the loop always has a node to
attach to. The method skips it when it returns.

The result should be sorted and contain every original node exactly once.
Checking the values alone would allow a method to allocate replacement nodes, so
save both sets of nodes before the call:

```csharp
[Prove, NoThrow]
static bool SortedUnion(ListNode? a, ListNode? b)
{
    Prove.Assume(Prove.Acyclic(a, nameof(ListNode.next)));
    Prove.Assume(Prove.Acyclic(b, nameof(ListNode.next)));
    Prove.Assume(Prove.Disjoint(a, b));
    Prove.Assume(Prove.Sorted(a, nameof(ListNode.val)));
    Prove.Assume(Prove.Sorted(b, nameof(ListNode.val)));
    var before = Prove.Nodes(a).Concat(Prove.Nodes(b));
    var result = new Solution().MergeTwoLists(a, b);
    return Prove.Sorted(result, nameof(ListNode.val)) && Prove.SameNodeSet(result, before);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the node types and operations from this section"
[<Prove; NoThrow>]
let SortedUnion (a: ListNode) (b: ListNode) =
    Prove.Assume(Prove.Acyclic(a, nameof a.next))
    Prove.Assume(Prove.Acyclic(b, nameof b.next))
    Prove.Assume(Prove.Disjoint(a, b))
    Prove.Assume(Prove.Sorted(a, nameof a.``val``))
    Prove.Assume(Prove.Sorted(b, nameof b.``val``))
    let before = Prove.Nodes(a).Concat(Prove.Nodes(b))
    let result = Solution().MergeTwoLists(a, b)
    Prove.Sorted(result, nameof a.``val``) && Prove.SameNodeSet(result, before)
```

What each part means here:

- **Both lists may be empty.**
- **`Disjoint` excludes any shared node**, including a shared end. Use this
  assumption only when the caller guarantees it. For example, if you pass the
  same one-node list twice to the usual in-place merge, the final assignment
  makes that node point back to itself.
- **`Sorted` checks signed integers that never go down.**
- **`SameNodeSet` checks identity and that the list ends in null.** Nodes with
  equal keys can appear in either order. A key is the value the list is sorted
  by, here `val`.
- **The original keys stay intact**, because the supported implementation can
  only change links.

Two faulty versions show what the spec catches. See the
[working and faulty implementations](../../tests/csharp/NodeSegments.cs).

| Mistake | Input | What goes wrong |
| --- | --- | --- |
| Choosing the larger head first | `[0]` and `[-1]` | The result is `[0, -1]`, which isn't sorted. |
| Dropping what is left of the second list | `[]` and `[0]` | The only node is lost. |

### What the prover checks in a merge loop

You can skip this section unless a merge proof is left open.

Partway through the loop, the nodes are in three sorted pieces: the output so
far, ending at a cursor, and what remains of each input. The prover works out
this arrangement and checks that:

- together, the pieces contain every input node exactly once
- the last output key is at most the first key of each remaining piece
- each step that continues strictly reduces the total number of remaining nodes
- at a return, every piece of the result is right, including the remainder
  attached at the end

It executes the compiled branches and field writes with keys that stand for any
integer. A link left on the cursor may still point into a remaining piece until
the next assignment overwrites it.

The [reference](../reference/linked-structures.md#splicing-disjoint-sorted-chains)
lists the supported operations.

### Recursive calls on disjoint chains

The same spec works for a recursive implementation. You don't need a depth limit
or an extra annotation in the method.

```csharp
public ListNode? MergeTwoLists(ListNode? a, ListNode? b)
{
    if (a == null) return b;
    if (b == null) return a;

    if (a.val <= b.val)
    {
        a.next = MergeTwoLists(a.next, b);
        return a;
    }

    b.next = MergeTwoLists(a, b.next);
    return b;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the node types and operations from this section"
    member this.MergeTwoLists(a: ListNode, b: ListNode) : ListNode =
        if obj.ReferenceEquals(a, null) then b
        elif obj.ReferenceEquals(b, null) then a
        elif a.``val`` <= b.``val`` then
            a.next <- this.MergeTwoLists(a.next, b)
            a
        else
            b.next <- this.MergeTwoLists(a, b.next)
            b
```

The proof uses induction on the **total number of nodes** in both lists. That
means it may assume a recursive call works, provided the call receives fewer
nodes in total. Take `1 → 4` and `2 → 3`. The method picks node 1 and recurses
on `4` and `2 → 3`, which is three nodes instead of four.

At each recursive call, the prover follows both arguments through the current
links. It verifies that the lists are sorted, disjoint, acyclic and strictly
smaller in total. The arguments can change places. Every link outside those
lists survives the call, including a link the caller changed before recursing.

The result of the call contains exactly the nodes that were passed in, and its
first key is the smallest of them. From this, the prover can verify that putting
`a` in front keeps the list sorted. It also checks the base cases, where one
list is null, and every return against the original snapshot. The proof assumes
enough call stack.

Two mistakes, on two different nodes that both have key zero:

- Changing the first recursive call to `MergeTwoLists(a.next, null)` drops the
  second node.
- Calling `MergeTwoLists(a, b)` instead repeats the same call with the same
  links, so it never finishes.

See the [recursive tests](../../tests/csharp/RecursiveChains.cs) and
[supported operations](../reference/linked-structures.md#splicing-disjoint-sorted-chains).

### Ownership across recursive calls

Read this section if your method makes several recursive calls one after another,
or passes the result of one call to the next. For example, this method from the
[ownership tests](../../tests/csharp/HeapFrames.cs) makes three:

```csharp
    public static OrderedNode? Normalize(OrderedNode? a, OrderedNode? b)
    {
        if (a == null || b == null) return a ?? b;
        if (b.val < a.val) (a, b) = (b, a);
        var x = Normalize(a.next, null);
        var y = Normalize(null, b);
        if (x != null && x == y) return null;
        a.next = Normalize(x, y);
        return a;
    }
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the node types and operations from this section"
let rec normalize (a: OrderedNode) (b: OrderedNode) =
    if obj.ReferenceEquals(a, null) then b
    elif obj.ReferenceEquals(b, null) then a
    else
        let first, second = if b.``val`` < a.``val`` then b, a else a, b
        let x = normalize first.next null
        let y = normalize null second
        if not (obj.ReferenceEquals(x, null)) && obj.ReferenceEquals(x, y) then null
        else
            first.next <- normalize x y
            first
```

The prover keeps track of which original nodes each argument can reach, and which
nodes remain under the caller's control. That is what "ownership" means here:

- A call can change links within its inputs.
- The returned head gives the caller access to the updated list as a whole.
- A saved pointer to the old head no longer describes a known list, because the
  call may have relinked it. Use the returned head.

After the first two lines of `Normalize`, both lists are nonempty and `a` holds
the smallest key. The method processes `a.next` and `b` separately and then
merges the two results. All three calls leave out `a`, so each receives fewer
nodes than the caller did.

Compare that with processing **all** of `a` and all of `b` separately, and then
recursing on both results. The last call receives every node, so the total length
is unchanged. The caller may hold just two references, but together they still
represent every input node. The prover can't show that this version ends, so the
claim stays open.

The [ownership tests](../../tests/csharp/HeapFrames.cs) also cover tree updates.
For a root with a single left child, assigning that same child to both links
produces a concrete failure of the tree requirement: a node in a tree can't have
two paths to it. See [binary tree algorithms](binary-trees.md).

## Sorting a linked list

To check a sort, assume only that the input reaches null. Save the original
nodes, call the sorter, and check both the order and the set of nodes:

```csharp
[Prove, NoThrow]
static bool SortedPermutation(ListNode? head)
{
    Prove.Assume(Prove.Acyclic(head, nameof(ListNode.next)));
    var before = Prove.Nodes(head);
    var result = new Solution().SortList(head);
    return Prove.Sorted(result, nameof(ListNode.val)) && Prove.SameNodeSet(result, before);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the node types and operations from this section"
[<Prove; NoThrow>]
let SortedPermutation (head: ListNode) =
    Prove.Assume(Prove.Acyclic(head, nameof head.next))
    let before = Prove.Nodes(head)
    let result = Solution().SortList(head)
    Prove.Sorted(result, nameof head.``val``) && Prove.SameNodeSet(result, before)
```

You need both halves of the last line. A method that returns null for every list
passes `Sorted`, and one that returns its input unchanged passes `SameNodeSet`.

The input can contain duplicates and any signed integer keys. The result must
visit every original node exactly once, with keys that never go down, and end at
null. The supported operations leave each node's key unchanged. Nodes with equal
keys can come out in either order.

### Insertion sort

An insertion sort takes one node at a time from the input and puts it in the
right place in a sorted output list. From the
[insertion sort examples](../../tests/csharp/ChainSegments.cs):

```csharp
    public static OrderedNode? Splice(OrderedNode? head)
    {
        var dummy = new OrderedNode();
        while (head != null)
        {
            var rest = head.next;
            var cursor = dummy;
            while (cursor.next != null && head.val > cursor.next.val)
                cursor = cursor.next;
            head.next = cursor.next;
            cursor.next = head;
            head = rest;
        }
        return dummy.next;
    }
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the node types and operations from this section"
let splice (head: OrderedNode) =
    let dummy = OrderedNode()
    let mutable current = head
    while not (obj.ReferenceEquals(current, null)) do
        let rest = current.next
        let mutable cursor = dummy
        while not (obj.ReferenceEquals(cursor.next, null)) && current.``val`` > cursor.next.``val`` do
            cursor <- cursor.next
        current.next <- cursor.next
        cursor.next <- current
        current <- rest
    dummy.next
```

The outer loop takes one node from the unsorted input. The inner loop scans the
sorted output, starting at the dummy node. The prover checks that:

- at every step, the scan advances, and the keys passed so far are at most the
  incoming key
- after the node is linked in, the output is sorted and contains exactly its
  previous nodes plus the incoming node

This catches a reversed comparison, which fails on keys `[1, 0]`. It also catches
an update that loses the part of the list that was already sorted.

### Merge sort

A top-down merge sort cuts the list in two, sorts each part and merges them. This
is `SortList` from the
[SortLinks example](../../examples/algorithms/SortLinks/Solution.cs). `Merge` is
the merge loop shown [earlier](#merging-sorted-linked-lists).

```csharp
    public ListNode? SortList(ListNode? head)
    {
        if (head == null || head.next == null) return head;

        var slow = head;
        var fast = head.next;
        while (fast != null && fast.next != null)
        {
            slow = slow.next!;
            fast = fast.next.next;
        }

        var mid = slow.next;
        slow.next = null;
        var left = SortList(head);
        var right = SortList(mid);
        return Merge(left, right);
    }
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the node types and operations from this section"
    member this.SortList(head: ListNode) : ListNode =
        if obj.ReferenceEquals(head, null) || obj.ReferenceEquals(head.next, null) then head
        else
            let mutable slow = head
            let mutable fast = head.next
            while not (obj.ReferenceEquals(fast, null)) && not (obj.ReferenceEquals(fast.next, null)) do
                slow <- slow.next
                fast <- fast.next.next
            let mid = slow.next
            slow.next <- null
            let left = this.SortList(head)
            let right = this.SortList(mid)
            this.MergeTwoLists(left, right)
```

The prover combines three checks:

1. **Find the cut.** The prover works out how far each cursor advances and
   checks the compiled loop for an arbitrary input length and iteration.
   If a cursor advances past the last node, the null check must stop the
   walk before another dereference. Clearing the link at position k must
   leave two nonempty lists, so 0 < k < n for a list of length n.
2. **Sort the parts.** The two parts are disjoint and strictly shorter, so by
   induction each result is sorted and contains exactly its input nodes.
   The returned head can differ from the pointer passed to the call.
   A part can skip recursion when the prover establishes that it contains
   exactly one node. For example, cutting immediately after the head
   allows the method to sort just the tail.
3. **Combine the results.** The prover checks the actual helper against
   the [two-list merge spec](#merging-sorted-linked-lists) on arbitrary
   sorted disjoint inputs. The caller must feed both sorted parts
   to that helper and return its result.

The starting position of `fast` matters. Suppose both cursors start at the head
of `[1, 0]`, and advance by one and two while the fast cursor and its successor
exist. After one step, `slow` is on the last node. Clearing that node's link cuts
nothing off, so the first recursive call receives the entire list again:

```text
keys [1,0]: repeats a recursive call without progress
```

Starting the fast cursor one node ahead, as `SortList` does, avoids this case.

The helper check in step 3 is for **all** sorted disjoint inputs. If your helper
is correct only for a narrower class of inputs, such as a first list with one
node, that check can fail. The sort can then be left unresolved even if the
caller only supplies inputs of that class.

See the [working and faulty implementations](../../tests/csharp/PartitionedCalls.cs)
and [supported operations](../reference/linked-structures.md#sorting-a-single-chain).
