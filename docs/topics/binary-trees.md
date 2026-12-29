# Prove binary tree algorithms

Your method mirrors a tree by swapping left and right. Does it swap them at
every node, or only at the root? A test tree with three nodes can't tell the
difference, because its two children have no children of their own.

This page shows how to write specs for methods that rearrange or edit trees, or
check their order. It covers:

- [mirroring a tree](#binary-tree-identity-and-mirroring), including trees with
  [several child fields](#rearranging-children-at-every-node) or a
  [list of children](#trees-with-array-or-list-children)
- [inserting, removing and replacing children](#editing-child-collections), and
  [moving a subtree](#moving-a-subtree)
- [flattening a tree in preorder](#flattening-a-tree-in-preorder)
- [counting nodes and testing keys](#read-only-tree-aggregates) in an unordered tree
- [finding the first match in postorder](#finding-the-first-match-in-postorder) by node identity
- [counting matches along a branch](#counting-matches-along-a-branch) with a dictionary
- [comparing traversal values](#comparing-traversal-values) from one or two trees
- [comparing a stack traversal with recursion](#comparing-a-stack-traversal-with-recursion)
- [comparing two recursive tree queries](#comparing-two-recursive-tree-queries) in C# or F#
- [checking the key order](#strict-in-order-tree-keys) of a binary search tree
- [preserving keys during a rotation](#preserving-keys-during-a-rotation)
- [searching for and inserting keys](#searching-and-inserting-keys) in an ordered tree
- [removing a key](#removing-a-key-from-a-binary-search-tree)

Read the next two sections and the mirroring example first. After that, go to
the kind of method you have. The exact code shapes the prover accepts are in the
[linked structure reference](../reference/linked-structures.md#binary-tree-transformations).

## Set up and run an example

Your tree class and your algorithm stay as they are. The spec is a separate
method or function that uses markers such as `Prove.TreeNodes`, which only the prover
understands. Copy the matching [C# annotations](../../annotations/Prove.cs) into
your project and use an optimized build. The tree markers throw at runtime, so
don't call the specs yourself.

For F#, use [Prove.fs](../../annotations/Prove.fs) for binary tree queries.
For snapshots, permutations and child collections,
[share the C# markers](linked-lists.md#share-markers-between-projects).
The examples use nullable node classes, `open System.Linq` for sequence
queries and `type Solution()` for member excerpts. Define helpers before
the specs that call them. The commands run the C# examples. Check your
compiled version separately because the prover recognizes specific patterns.

The repository has small projects for the examples on this page. To check the
mirroring example, get Z3 and the source as described in
[Run from source](../cli.md#run-from-source), then run these commands from the
repository root:

```sh
dotnet build examples/algorithms/InvertTree -c Proof
dotnet run -c Release --project src/DotNetProve -- \
  examples/algorithms/InvertTree/bin/Proof/net10.0/InvertTree.dll --widths 32,64
```

`-c Proof` selects the optimized configuration of these projects that includes
the specs. `--widths 32,64` repeats the check for 32-bit and 64-bit processes.
Times will vary.

```text
ok   MirrorsEveryNode (nint 32): proved [114 ms]
ok   MirrorsEveryNode (nint 64): proved [115 ms]
```

## The markers in plain words

A node's **identity** is which object it is, whatever value it holds. A
**subtree** is a node together with everything below it.

The examples in this table use a small tree. Its root holds 2, with 1 on the left
and 3 on the right:

```text
    2
   / \
  1   3
```

| Marker | What it means | On this tree |
| --- | --- | --- |
| `Prove.IsTree(root, nameof(TreeNode.left), nameof(TreeNode.right))` | The named fields form a finite tree, with exactly one path from the root to each node. Null counts as an empty tree. | True. It would be false if both fields of the root pointed to the same node, or if node 3 pointed back to the root. |
| `Prove.PostOrder(root)` | The nodes themselves, with each parent after its children. | Nodes 1, 3, 2 in that order. |
| `Prove.TreeValues(root, nameof(TreeNode.val), TreeOrder.PreOrder)` | Visit the node before its children. Keep duplicates. | `[2, 1, 3]` |
| `Prove.TreeValues(root, nameof(TreeNode.val), TreeOrder.Leaves)` | Keep only nodes with no children. | `[1, 3]` |
| `Prove.TreeLevels(root, nameof(TreeNode.val))` | One row of values per depth in the child order given to `IsTree`. | `[[2], [1, 3]]` |
| `Prove.TreeNodes(root)` | A snapshot of all the nodes and their child links at the moment of this call. Later changes don't affect it. | Three nodes: 2 with children 1 and 3, and two nodes without children. |
| `Prove.SameTree(result, before)` | The same root, the same nodes and the same child links as in the snapshot. | True for a method that only reads the tree. |
| `Prove.PermutedChildren(result, before, ChildOrder.Reverse)` | The same root and nodes, with the order of the children reversed at every node. | True if 3 is now on the left and 1 on the right. |
| `Prove.PermutedChildren(result, before, …)` | The same root and nodes. You name which original child belongs in each position. | See [several child fields](#rearranging-children-at-every-node). |
| `Prove.StrictlyIncreasingInOrder(root, nameof(TreeNode.val))` | Visit the left subtree, then the node, then the right subtree. Each `int` key must be larger than the one before. | True: the keys are 1, 2, 3. |
| `Prove.TreeKeys(root, nameof(TreeNode.val))` | A snapshot of the set of keys in the tree. | The set {1, 2, 3}. |

Take a snapshot before you call your method, so that you can compare the result
with the original tree. The markers for [editing](#editing-child-collections) and
[moving](#moving-a-subtree) children are explained in those sections.

## Binary tree identity and mirroring

Here is a method that mirrors a tree, from the
[InvertTree example](../../examples/algorithms/InvertTree/Solution.cs):

```csharp
    public TreeNode? InvertTree(TreeNode? root)
    {
        if (root == null) return null;
        (root.left, root.right) = (InvertTree(root.right), InvertTree(root.left));
        return root;
    }
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses tree types and helpers from this section"
    member this.InvertTree(root: TreeNode) : TreeNode =
        if not (obj.ReferenceEquals(root, null)) then
            let left = this.InvertTree(root.right)
            root.right <- this.InvertTree(root.left)
            root.left <- left
        root
```

In the spec, name the two child fields, save the original links, and compare:

```csharp
[Prove, NoThrow]
static bool MirrorsEveryNode(TreeNode? root)
{
    Prove.Assume(Prove.IsTree(root, nameof(TreeNode.left), nameof(TreeNode.right)));
    var before = Prove.TreeNodes(root);
    return Prove.PermutedChildren(new Solution().InvertTree(root), before,
        nameof(TreeNode.right), nameof(TreeNode.left));
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses tree types and helpers from this section"
[<Prove; NoThrow>]
let mirrorsEveryNode (root: TreeNode) =
    Prove.Assume(Prove.IsTree(root, nameof root.left, nameof root.right))
    let before = Prove.TreeNodes(root)
    Prove.PermutedChildren(Solution().InvertTree(root), before, ChildOrder.Reverse)
```

`IsTree` allows null, or a finite tree with a unique path to each node. This
excludes cycles and shared children. `IsTree` names the destinations,
left then right. The C# call to `PermutedChildren` lists the sources,
right then left. The F# call requests the same order with `ChildOrder.Reverse`.
The root keeps its identity and the exchange
must hold **at every node**, including nodes with only one child.

`[NoThrow]` on the spec also checks that no
[exception can escape](exceptions.md#checking-for-exceptions).

The compiler can reorder local variables or use tuple assignment. The prover
follows the field accesses in the compiled method, so you can write the swap
either way.

### See a mirror fail

This method from the [tree tests](../../tests/csharp/NodeTrees.cs) swaps only the
root's children. Here the child fields are named `A` and `B`:

```csharp
    static BranchNode? Shallow(BranchNode? p)
    {
        if (p != null) (p.A, p.B) = (p.B, p.A);
        return p;
    }
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses tree types and helpers from this section"
let shallow (p: BranchNode) =
    if not (isNull p) then
        let a = p.A
        p.A <- p.B
        p.B <- a
    p
```

The report describes a small tree that shows the mistake. It numbers the nodes,
and 0 stands for null:

```text
root 1, child IDs [2,0] (0 is null), node 2 children [0,4]: node 2 expected [4,0], got [0,4]
```

1. The root is node 1. Its first child is node 2, and it has no second child.
2. Node 2 has only a second child, node 4.
3. A mirrored tree has node 4 as the **first** child of node 2. The method never
   visited node 2, so node 4 is still second.

Another mistake is to read a child after overwriting its field. The method then
gets the new child instead of the original, and can process the same subtree
twice.

### How the proof covers every tree

You can skip this section if you only want to write specs.

The prover uses **induction** on the size of the tree. It checks that the method
is right for an empty tree. Then it checks one arbitrary nonempty tree, and there
it may assume that recursive calls on smaller trees are right. Together, these
two checks cover trees of any size.

For a root that isn't null:

- The two nonempty subtrees are disjoint, meaning they share no nodes, and each
  is strictly smaller than the whole tree.
- Each recursive call must receive a child or null. It returns the same child
  object, and its writes stay inside that subtree.
- The prover tracks the effect of each call on each subtree and checks the final
  links of the root.

See [tree examples](../../tests/csharp/NodeTrees.cs) and the
[supported transformations](../reference/linked-structures.md#binary-tree-transformations).

### Rearranging children at every node

A quadtree divides a square into four quarters, so each node has four children:
northwest, northeast, southeast and southwest. This method from the
[RotateTree example](../../examples/algorithms/RotateTree/Solution.cs) turns the
picture a quarter turn clockwise:

```csharp
    public Quad? RotateClockwise(Quad? root)
    {
        if (root == null) return null;
        var nw = root.NW;
        root.NW = RotateClockwise(root.SW);
        root.SW = RotateClockwise(root.SE);
        root.SE = RotateClockwise(root.NE);
        root.NE = RotateClockwise(nw);
        return root;
    }
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses tree types and helpers from this section"
    member this.RotateClockwise(root: Quad) : Quad =
        if not (isNull root) then
            let nw = root.NW
            root.NW <- this.RotateClockwise(root.SW)
            root.SW <- this.RotateClockwise(root.SE)
            root.SE <- this.RotateClockwise(root.NE)
            root.NE <- this.RotateClockwise(nw)
        root
```

For a tree with more than two children, list the fields in order in `IsTree`.
Then use `PermutedChildren` to say which **original** child belongs in each
position. The sources follow the same order as the fields in `IsTree`:

```csharp
[Prove, NoThrow]
static bool EveryQuadrant(Quad? root)
{
    Prove.Assume(Prove.IsTree(root, nameof(Quad.NW), nameof(Quad.NE), nameof(Quad.SE), nameof(Quad.SW)));
    var before = Prove.TreeNodes(root);
    var result = new Solution().RotateClockwise(root);
    return Prove.PermutedChildren(result, before,
        nameof(Quad.SW), nameof(Quad.NW), nameof(Quad.NE), nameof(Quad.SE));
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses tree types and helpers from this section"
[<Prove; NoThrow>]
let everyQuadrant (root: Quad) =
    Prove.Assume(Prove.IsTree(root, nameof root.NW, nameof root.NE, nameof root.SE, nameof root.SW))
    let before = Prove.TreeNodes(root)
    let result = Solution().RotateClockwise(root)
    Prove.PermutedChildren(result, before,
                           nameof root.SW, nameof root.NW, nameof root.NE, nameof root.SE)
```

Read the two lists side by side:

| Position in `IsTree` | Source in `PermutedChildren` |
| --- | --- |
| `NW` | receives the old `SW` |
| `NE` | receives the old `NW` |
| `SE` | receives the old `NE` |
| `SW` | receives the old `SE` |

This must hold at every level of the tree. All nodes keep their identities,
including the root.

For reverse field order, you can pass `ChildOrder.Reverse` in place of the names.
With three children, the middle
child then stays in its position, and its own children must still be mirrored.

The prover checks the empty tree and every combination of present and absent
children at a nonempty root. Each present child stands for an arbitrary finite
subtree. At a recursive call, the prover checks that the argument is smaller, and
then applies the rearrangement you asked for to that subtree. A saved reference
and a field that point to the same child see the same changes.

#### A subtree rotated twice

Rotating three children from `[A, B, C]` to `[B, C, A]` twice gives `[C, A, B]`,
which is wrong. The [double rotation test](../../tests/csharp/RecursiveShapes.cs)
visits one subtree two times:

```text
root 1, child IDs [0,3,0] (0 is null), node 3 children [0,5,0]: node 3 expected [5,0,0], got [0,0,5]
```

The root's middle child, node 3, has one child of its own, node 5, also in the
middle. Visiting that subtree twice puts node 5 last, and the spec requires it
first. The prover replays the compiled method on the three nodes before it
reports the counterexample.

### Trees with array or list children

When a node keeps its children in an array or a `List<T>`, give `IsTree` the name
of that one field. The number of children can differ at every node. This method
mirrors the tree by visiting the children and then reversing their order:

```csharp
public class Node
{
    public List<Node?> Children = [];
}

static Node? Mirror(Node? root)
{
    if (root == null) return null;
    foreach (var child in root.Children)
        Mirror(child);
    root.Children.Reverse();
    return root;
}

[Prove, NoThrow]
static bool MirrorsChildren(Node? root)
{
    Prove.Assume(Prove.IsTree(root, nameof(Node.Children)));
    var before = Prove.TreeNodes(root);
    return Prove.PermutedChildren(Mirror(root), before, ChildOrder.Reverse);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the C# child collection markers"
[<AllowNullLiteral>]
type Node =
    val Children: ResizeArray<Node>
    new () = { Children = ResizeArray() }

let rec mirror (root: Node) =
    if not (isNull root) then
        for child in root.Children do
            mirror child |> ignore
        root.Children.Reverse()
    root

[<Prove; NoThrow>]
let mirrorsChildren (root: Node) =
    Prove.Assume(Prove.IsTree(root, nameof root.Children))
    let before = Prove.TreeNodes(root)
    Prove.PermutedChildren(mirror root, before, ChildOrder.Reverse)
```

For a node with `n` slots, `ChildOrder.Reverse` puts the old child from
`n - 1 - i` into slot `i`. Use `ChildOrder.Original` to keep every slot in place.
The earlier `Mirrored` and `SameTree` markers express these same orders.

What the proof covers and assumes:

- The root can be null.
- Each node must have a collection that isn't null. The collection can be empty,
  and it can contain null slots. A **slot** is one position in the collection.
- Each reachable node has a unique path from the root.
- Nodes can share empty collections.
- The proof assumes enough call stack.

The prover follows one arbitrary original slot. After a reversal, slot `j`
appears at `Count - 1 - j`. With three children, slot 0 moves to slot 2. A
recursive call on the child in that slot reverses the order throughout its
subtree and keeps the same child object.

Each pass through the loop must move on to the next child and leave the visited
part in the expected order. Since the slot was arbitrary, this covers every child
without a fixed limit on the number of visits.

For instance, a loop that skips the first child still leaves the root's own order
correct. Give that child two different leaves, and their order exposes the error:

```text
root with one child slot, child 0 has two leaves: wrong order of grandchildren
```

See the [array and list tests](../../tests/csharp/ChildCollections.cs) and
[supported loop forms](../reference/linked-structures.md#child-collections).

### Editing child collections

Suppose a method inserts, removes or replaces a child at an index. This one is
from the [TreeEdits example](../../examples/algorithms/TreeEdits/Solution.cs):

```csharp
    public static void Insert(Node? parent, int index, Node? child)
    {
        if (parent == null || index < 0 || index > parent.Children.Count) return;
        parent.Children.Insert(index, child);
    }
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses tree types and helpers from this section"
let insert (parent: Node) index (child: Node) =
    if not (isNull parent) && index >= 0 && index <= parent.Children.Count then
        parent.Children.Insert(index, child)
```

An edit like this can change which nodes are in the tree. A good spec checks the
number of children, the object at the edited slot and the order of every child
that stays. The count alone would miss a method that always removes slot zero.

This spec checks insertion at the root for every `int` index, including negative
ones:

```csharp
[Prove, NoThrow]
static bool Insertion(Node? root, int index, Node? child)
{
    Prove.Assume(Prove.IsTree(root, nameof(Node.Children)));
    Prove.Assume(Prove.IsTree(child, nameof(Node.Children)));
    Prove.Assume(Prove.DisjointTrees(root, child));
    var before = Prove.TreeNodes(root);
    TreeEditor.Insert(root, index, child);
    return Prove.ChildInserted(root, before, index, child);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses tree types and helpers from this section"
[<Prove; NoThrow>]
let insertion (root: Node) index (child: Node) =
    Prove.Assume(Prove.IsTree(root, nameof root.Children))
    Prove.Assume(Prove.IsTree(child, nameof child.Children))
    Prove.Assume(Prove.DisjointTrees(root, child))
    let before = Prove.TreeNodes(root)
    insert root index child
    Prove.ChildInserted(root, before, index, child)
```

`DisjointTrees` says that the two trees share no nodes and no lists that can
change. Use it only when callers guarantee that. For example, if two roots share
one empty list, inserting the second root under the first also makes the second
root its own child.

Pick the marker for the edit you expect. The examples start with children
`[A, B, C]`:

| Postcondition | Expected change | Example |
| --- | --- | --- |
| `ChildInserted(root, before, index, child)` | Insert before the specified slot. An index equal to the count appends. | Inserting X at 1 gives `[A, X, B, C]`. |
| `ChildRemoved(root, before, index)` | Drop the specified slot and shift all later slots left. | Removing slot 1 gives `[A, C]`. |
| `ChildReplaced(root, before, index, child)` | Change only the specified slot. | Replacing slot 1 with X gives `[A, X, C]`. |
| `ChildRemovedAtEveryNode(root, before, index)` | Remove that slot wherever it exists throughout the retained tree. | Removing slot 1 gives `[A, C]`, and slot 1 is also removed at A, at C and at every node below them that has one. |

A null child still occupies a slot. A null root or an invalid index leaves the
root's slots unchanged.

#### Removing a slot at every node

With the recursive rule, nodes further down can still change when the index is
invalid at the root. For example, a parent with one child has no slot 1, but that
child might have two children. Stopping at the parent would leave an extra
grandchild.

```csharp
static void Prune(Node? root, int index)
{
    if (root == null) return;
    if (index >= 0 && index < root.Children.Count)
        root.Children.RemoveAt(index);
    foreach (var child in root.Children)
        Prune(child, index);
}

[Prove, NoThrow]
static bool RecursiveRemoval(Node? root, int index)
{
    Prove.Assume(Prove.IsTree(root, nameof(Node.Children)));
    var before = Prove.TreeNodes(root);
    Prune(root, index);
    return Prove.ChildRemovedAtEveryNode(root, before, index);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses tree types and helpers from this section"
let rec prune (root: Node) index =
    if not (isNull root) then
        if index >= 0 && index < root.Children.Count then
            root.Children.RemoveAt(index)
        for child in root.Children do
            prune child index

[<Prove; NoThrow>]
let recursiveRemoval (root: Node) index =
    Prove.Assume(Prove.IsTree(root, nameof root.Children))
    let before = Prove.TreeNodes(root)
    prune root index
    Prove.ChildRemovedAtEveryNode(root, before, index)
```

For removal at index `i`, the prover follows a retained child at original
position `j`. If `j > i` and the removal happened, the child must now be at
`j - 1`. Otherwise it stays at `j`. With `[A, B, C]` and `i = 1`, C moves from 2
to 1, and A stays at 0. The proof uses the current position to check that each
retained subtree is processed exactly once.

Removed subtrees can leave the result before or after the recursive calls. The
recursive spec makes no promise about what they finally contain.

See the [working and faulty edits](../../tests/csharp/ChildEdits.cs) and
[supported child edits](../reference/linked-structures.md#indexed-child-edits).

### Moving a subtree

Moving a child from one parent to another changes two lists, or just one when
both arguments are the same parent. It can also go wrong in a way that an edit
can't: moving a node into its own subtree cuts that part off from the tree and
creates a cycle.

Use one snapshot that covers both parents. `Prove.IsForest` says that both inputs
belong to a finite set of trees:

- each node owns its list
- each child that isn't null has one parent
- there are no cycles

Either input can be null. The inputs can be the same node, one can be above the
other, or they can be in separate branches. `Prove.ForestNodes` takes the
snapshot, and `Prove.ChildMoved` describes the expected result.

```csharp
[Prove, NoThrow]
static bool Transfer(Node? source, int from, Node? destination, int to)
{
    Prove.Assume(Prove.IsForest(source, destination, nameof(Node.Children)));
    var before = Prove.ForestNodes(source, destination);
    Move(source, from, destination, to);
    return Prove.ChildMoved(source, from, destination, to, before);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses tree types and helpers from this section"
[<Prove; NoThrow>]
let transfer (source: Node) fromIndex (destination: Node) toIndex =
    Prove.Assume(Prove.IsForest(source, destination, nameof source.Children))
    let before = Prove.ForestNodes(source, destination)
    move source fromIndex destination toIndex
    Prove.ChildMoved(source, fromIndex, destination, toIndex, before)
```

The destination index is measured **after removal**. Take a parent with
`[A, B, C]` and move slot 0 within it. Removing A leaves `[B, C]`:

- Moving to slot 2 gives `[B, C, A]`.
- Moving to slot 3 is invalid, because only slots 0 to 2 can take an insertion.

A null child is a slot too. These cases must leave the forest unchanged:

- a missing parent
- an invalid index
- a destination inside the selected subtree

The last case needs a search. Checking `child == destination` alone misses a
grandchild. This version searches the whole subtree before it moves anything, and
it needs no loop annotations:

```csharp
static bool Contains(Node? root, Node target)
{
    if (root == null) return false;
    if (root == target) return true;
    for (int k = 0; k < root.Children.Count; k++)
        if (Contains(root.Children[k], target)) return true;
    return false;
}

static void Move(Node? source, int from, Node? destination, int to)
{
    if (source == null || destination == null) return;
    if ((uint)from >= (uint)source.Children.Count) return;
    int limit = destination.Children.Count;
    if (source == destination) limit--;
    if ((uint)to > (uint)limit) return;
    var child = source.Children[from];
    if (Contains(child, destination)) return;
    source.Children.RemoveAt(from);
    destination.Children.Insert(to, child);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses tree types and helpers from this section"
let rec contains (root: Node) (target: Node) =
    not (isNull root) &&
        (obj.ReferenceEquals(root, target) || Seq.exists (fun n -> contains n target) root.Children)

let move (source: Node) fromIndex (destination: Node) toIndex =
    if not (isNull source) && not (isNull destination) &&
       fromIndex >= 0 && fromIndex < source.Children.Count then
        let limit =
            if obj.ReferenceEquals(source, destination) then destination.Children.Count - 1
            else destination.Children.Count
        let child = source.Children[fromIndex]
        if toIndex >= 0 && toIndex <= limit && not (contains child destination) then
            source.Children.RemoveAt(fromIndex)
            destination.Children.Insert(toIndex, child)
```

The prover checks that each search call goes down to a child, and that no match
was missed among the children already searched. It follows the selected slot and
every sibling that stays, by identity. Only the two parents' lists can change, so
everything inside the moved subtree is preserved.

If the caller guarantees a legal move, add
`Prove.Assume(Prove.CanMoveChild(source, from, destination, to))`
before the snapshot. This excludes invalid indices, missing parents and moves
that would create a cycle. It still permits reordering under one parent.

See the [positive and negative tests](../../tests/csharp/ChildMoves.cs)
and [support limits](../reference/linked-structures.md#subtree-moves).

## Flattening a tree in preorder

Preorder visits the root, then the left subtree, then the right subtree.
Flattening should leave a single chain along right links. Every left
link should be null, and the chain must end after the final original node.

```csharp
static IEnumerable<Tree> Preorder(Tree? node)
{
    if (node == null) yield break;
    yield return node;
    foreach (var n in Preorder(node.Left)) yield return n;
    foreach (var n in Preorder(node.Right)) yield return n;
}

[Prove, NoThrow]
static bool CheckFlatten(Tree? root)
{
    Prove.Assume(Prove.IsTree(root, nameof(Tree.Left), nameof(Tree.Right)));
    var before = Preorder(root).ToArray();
    Flatten(root);
    foreach (var node in before)
    {
        if (root != node || node.Left != null) return false;
        root = node.Right;
    }
    return root == null;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses tree types and helpers from this section"
let rec preorder (node: Tree) = seq {
    if not (isNull node) then
        yield node
        yield! preorder node.Left
        yield! preorder node.Right
}

[<Prove; NoThrow>]
let checkFlatten (root: Tree) =
    Prove.Assume(Prove.IsTree(root, nameof root.Left, nameof root.Right))
    let before = preorder root |> Seq.toArray
    flatten root
    let mutable current = root
    let mutable valid = true
    for node in before do
        if not (obj.ReferenceEquals(current, node)) || not (isNull node.Left) then
            valid <- false
        current <- node.Right
    valid && isNull current
```

The [loop](../../examples/algorithms/Validation/Algorithms.cs) follows
right links from the left child to find a free link. Attaching the
original right subtree there puts it after every node of the left
subtree in preorder. Writing directly to the left child's right link
would lose a grandchild already there.

The prover checks the iterator's yield order and the comparison loop.
For each step of the implementation it checks that the current root
has a null left link and the rest of the tree has the required preorder.
The remaining tree has one fewer node. The proof treats the saved
traversal as a mathematical snapshot and assumes sufficient stack and
successful allocation. See [supported code shapes](../reference/linked-structures.md#preorder-chains).

## Read-only tree aggregates

Suppose two different leaves both have key 7. A leaf count must include
both. A set of keys contains 7 only once, so count nodes by traversing
the tree. Here `Walk` is the [preorder iterator](#flattening-a-tree-in-preorder)
with child fields `L` and `R`.

```csharp
[Prove, NoThrow]
public static bool CheckLeafCount(Tree? root)
{
    Prove.Assume(Prove.IsTree(root, nameof(Tree.L), nameof(Tree.R)));
    return LeafCount(root) == Walk(root).LongCount(p => p.L == null && p.R == null);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses tree types and helpers from this section"
[<Prove; NoThrow>]
let checkLeafCount (root: Tree) =
    Prove.Assume(Prove.IsTree(root, nameof root.L, nameof root.R))
    leafCount root = (walk root).LongCount(fun p -> isNull p.L && isNull p.R)
```

An empty tree has zero leaves. At a node with no children the answer is
one. Otherwise the answer is the sum of the two subtree counts. A method
that counts a node as a leaf whenever *either* child is null fails on a
root whose only child has two leaves. It returns one when the answer is two.

For a maximum, repeated keys make no difference. Save a set of keys before
the call and specify the value the method should return on an empty tree.

```csharp
[Prove, NoThrow]
public static bool CheckLargestKey(Tree? root)
{
    Prove.Assume(Prove.IsTree(root, nameof(Tree.L), nameof(Tree.R)));
    var keys = Prove.TreeKeys(root, nameof(Tree.Key));
    return LargestKey(root) == keys.DefaultIfEmpty(int.MinValue).Max();
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses tree types and helpers from this section"
[<Prove; NoThrow>]
let checkLargestKey (root: Tree) =
    Prove.Assume(Prove.IsTree(root, nameof root.L, nameof root.R))
    let keys = Prove.TreeKeys(root, nameof root.Key)
    largestKey root = keys.DefaultIfEmpty(System.Int32.MinValue).Max()
```

The prover checks the empty case and each combination of present children.
For each present child it assumes the query returns the specified result
on that smaller tree. It executes the compiled method to check the result
at the parent. This covers every finite depth with sufficient call stack.
No key ordering is assumed. An inconclusive induction step leaves the
claim open. A counterexample lists keys in preorder with `_` for null.

See the [specs](../../examples/algorithms/Transfer/Proof.cs) for threshold and
branch predicates and the [supported operations](../reference/linked-structures.md#read-only-tree-aggregates).

## Comparing two recursive tree queries

A tree has a root and just one right leaf. Its depth is two. Suppose
`MaxDepth` accidentally reads the left link twice. The arithmetic that
combines two child heights is correct, yet the method returns one.

Here is how the F# [solution](../../examples/algorithms/MaxDepth/Solution.fs)
and [spec](../../examples/algorithms/MaxDepth/Proof.fs) fit together.
The solution picks the longer branch, then adds one. The spec counts
the root on each candidate path, then picks the longer path. This
example leaves out the unused node value and extra constructors.

```csharp
public class TreeNode
{
    public int val;
    public TreeNode? left;
    public TreeNode? right;

    public TreeNode(int val = 0, TreeNode? left = null, TreeNode? right = null)
    {
        this.val = val;
        this.left = left;
        this.right = right;
    }
}

public class Solution
{
    public int MaxDepth(TreeNode? root) =>
        root == null ? 0 : Height(MaxDepth(root.left), MaxDepth(root.right));

    internal static int Height(int left, int right) => 1 + Math.Max(left, right);
}

static class Proof
{
    static long LongestPath(TreeNode? node)
    {
        if (node == null) return 0;
        long left = 1 + LongestPath(node.left);
        long right = 1 + LongestPath(node.right);
        return left >= right ? left : right;
    }

    [Prove, NoThrow, NoOverflow]
    static bool DepthMatchesLongestPath(TreeNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(TreeNode.left), nameof(TreeNode.right)));
        long expected = LongestPath(root);
        Prove.Assume(expected <= 10000);
        return new Solution().MaxDepth(root) == expected;
    }
}
```

<div class="fs-alt"></div>

```fsharp
// Solution.fs
[<AllowNullLiteral>]
type TreeNode =
    val mutable left: TreeNode
    val mutable right: TreeNode
    new(left, right) = { left = left; right = right }

type Solution() =
    static member internal Height(left: int, right: int) = 1 + max left right

    member this.MaxDepth(root: TreeNode) : int =
        if isNull root then 0
        else Solution.Height(this.MaxDepth(root.left), this.MaxDepth(root.right))

// Proof.fs
let rec private longestPath (node: TreeNode) =
    if isNull node then 0L
    else
        let left = 1L + longestPath node.left
        let right = 1L + longestPath node.right
        if left >= right then left else right

[<Prove; NoThrow; NoOverflow>]
let DepthMatchesLongestPath (root: TreeNode) =
    Prove.Assume(Prove.IsTree(root, nameof root.left, nameof root.right))
    let expected = longestPath root
    Prove.Assume(expected <= 10000L)
    int64 (Solution().MaxDepth(root)) = expected
```

`IsTree` tells the verifier each child leads to a smaller, disjoint
subtree. The verifier checks the empty case and each combination of
present children. At a parent it can use the answer for a child only
after checking that the recursive call goes to that child and that
the child's answer is within the limit. The limit applies to the path
length. It does not control how many recursive calls the verifier runs.

For the two-node example, the child answers are zero and one. The reference
chooses the larger of one and two. The faulty solution combines zero and
zero and adds one. Run `python3 examples/algorithms/check.py --fsharp MaxDepth`
to check the original. Use `--leetcode` for the [C# spec](../../examples/algorithms/MaxDepth/Proof.cs).

The same comparison can check a [node count](../../tests/csharp/NodeTrees.cs)
that visits the two children in the opposite order. See the
[supported expressions and assumptions](../reference/linked-structures.md#recursive-tree-comparisons).

## Comparing a stack traversal with recursion

A good node has a value at least as large as every ancestor. Imagine a
root with value 3, a left child with value 1 and a right child with value 3.
Two nodes qualify. The left child falls below 3 and the right child ties it.

The [F# spec](../../examples/algorithms/GoodNodes/Proof.fs) asks whether
`Solution().GoodNodes(root) = count root Int32.MinValue`. The solution
manages a stack. The spec uses recursion to count the current node and
both subtrees independently. The second argument records the greatest
value seen before the current node. Starting at the minimum integer
allows the root to qualify.

Here is what the verifier checks as the stack changes. The right child
is on top because the loop pushes it last.

| Just processed | Count so far | Nodes still pending, top first | Good nodes remaining | Total |
| --- | ---: | --- | ---: | ---: |
| Nothing | 0 | Root | 2 | 2 |
| Root | 1 | Right, left | 1 | 2 |
| Right | 2 | Left | 0 | 2 |
| Left | 2 | Empty | 0 | 2 |

For an arbitrary node, the verifier checks that the loop sends each
child the same ancestor maximum as the recursive call. Adding the count
so far to the counts for the pending subtrees must give the same total
before and after the step. Each pop removes a node. Pushing its children
puts back only the subtrees below it, so there is one fewer node left
to visit. When the stack is empty the running count is the answer.

The same reasoning works for a maximum. In [Longest ZigZag](../../examples/algorithms/LongestZigZag/Proof.cs)
each pending node carries two lengths. Take the maximum of the best
length seen so far and the best length in each pending subtree. The
verifier checks that this maximum stays the same.

Both specs assume a nonempty tree with the problem's node limit. The
verifier checks the size function too. See the [supported stack operations](../reference/linked-structures.md#tree-traversals-with-a-stack)
and the [negative tests](../../tests/csharp/StackComparisons.cs).

## Finding the first match in postorder

Suppose `p` and `q` have the same parent `a`, with another node `r` above it.

```text
    r
   /
  a
 / \
p   q
```

`Prove.PostOrder(r)` visits `p, q, a, r`. Both `a` and `r` contain both
targets in their subtrees. Asking for the first such node gives `a`.
If the targets are `a` and `q`, the answer is still `a` because a subtree
includes its own root.

The [C# spec](../../examples/algorithms/LowestCommonAncestor/Proof.cs)
uses LINQ to state the question. The [F# spec](../../examples/algorithms/LowestCommonAncestor/Proof.fs)
uses the same traversal and compares the result with `Object.ReferenceEquals`.

```csharp
// Descendants precede their ancestors, so the first match is the lowest.
static TreeNode FirstMatch(TreeNode? root, TreeNode? p, TreeNode? q) =>
    Prove.PostOrder(root).First(node =>
        Prove.PostOrder(node).Contains(p) && Prove.PostOrder(node).Contains(q));

[Prove, NoThrow, NoOverflow]
static bool FirstContainingSubtree(TreeNode? root, TreeNode? p, TreeNode? q)
{
    Prove.Assume(Prove.IsTree(root, nameof(TreeNode.left), nameof(TreeNode.right)));
    Prove.Assume(Prove.PostOrder(root).LongCount() <= 100000);
    Prove.Assume(Prove.PostOrder(root).All(node => node.GetType() == typeof(TreeNode)));
    Prove.Assume(Prove.PostOrder(root).Contains(p));
    Prove.Assume(Prove.PostOrder(root).Contains(q));
    Prove.Assume(!ReferenceEquals(p, q));
    return ReferenceEquals(new Solution().LowestCommonAncestor(root!, p!, q!), FirstMatch(root, p, q));
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses tree types and helpers from this section"
open System
open System.Linq

let private firstMatch (root: TreeNode) (p: TreeNode) (q: TreeNode) =
    Prove.PostOrder(root).First(fun node ->
        Prove.PostOrder(node).Contains(p) && Prove.PostOrder(node).Contains(q))

[<Prove; NoThrow; NoOverflow>]
let FirstContainingSubtree (root: TreeNode) (p: TreeNode) (q: TreeNode) =
    Prove.Assume(Prove.IsTree(root, nameof root.left, nameof root.right))
    Prove.Assume(Prove.PostOrder(root).LongCount() <= 100000L)
    Prove.Assume(Prove.PostOrder(root).All(fun node -> (Unchecked.nonNull (box node)).GetType() = typeof<TreeNode>))
    Prove.Assume(Prove.PostOrder(root).Contains(p))
    Prove.Assume(Prove.PostOrder(root).Contains(q))
    Prove.Assume(not (Object.ReferenceEquals(p, q)))
    Object.ReferenceEquals(Solution().LowestCommonAncestor(root, p, q), firstMatch root p q)
```

The type check matters because the dictionary uses the default comparer.
A derived class could override equality or hashing. With plain nodes,
two nodes with the same value still have distinct identities.

The implementation pushes a finish entry before pushing the children.
The verifier executes both kinds of stack entry. It checks which child
runs first and what the parent reads when it finishes. For each subtree
it tracks which targets are present, whether one is the subtree root,
and what the implementation stores or returns. It also tracks whether
the returned node agrees with the first match in the spec.

Starting with the empty subtree, the verifier combines every compatible
pair of child states with each possible placement at the root. Once no
new states appear, another level cannot change the set. Every state
containing both targets must yield the same node as the spec. A failed
comparison can report a tree using `p`, `q`, `x` for an unmarked node,
and `_` for a missing child.

Change `&&` to `||` and the spec asks for the first of the two targets in
postorder. The [first marked node example](../../tests/node-traversal/PostorderQueries.cs)
shows why child order matters for that question. See the
[supported postorder searches](../reference/linked-structures.md#postorder-searches).

## Counting matches along a branch

A root with two children, all holding zero, has five nonempty downward
paths whose sum is zero. Three start at the root and each child also
has a one-node path. If the first child leaves its prefix in the
dictionary, the other child sees an extra start.

For [Path Sum III](../leetcode/proof-steps.md#path-sum-iii), specify the
starts as a sequence of earlier running totals. A path ending here has
the required sum when subtracting its starting prefix gives the target.
The initial zero lets the path start at the root. Count matches before
appending the current prefix to exclude an empty path.

Here is the public check from the [C# proof](../../examples/algorithms/PathSum/Proof.cs).
The [F# proof](../../examples/algorithms/PathSum/Proof.fs) uses the same
reference calculation with `Linq.Enumerable.Count` and `Append`.

```csharp
static long Size(TreeNode? node) =>
    node == null ? 0L : 1L + Size(node.left) + Size(node.right);

static int Matches(IEnumerable<long> starts, long end, int target) =>
    starts.Count(start => end - start == target);

// Each earlier prefix gives one possible start for a nonempty path ending here.
static int CountFrom(TreeNode? node, int target, long before, IEnumerable<long> starts)
{
    if (node == null) return 0;
    long end = before + node.val;
    var next = starts.Append(end);
    return Matches(starts, end, target) +
        CountFrom(node.left, target, end, next) +
        CountFrom(node.right, target, end, next);
}

[Prove, NoThrow, NoOverflow]
static bool CountPaths(TreeNode? root, int target)
{
    Prove.Assume(Prove.IsTree(root, nameof(TreeNode.left), nameof(TreeNode.right)));
    Prove.Assume(Size(root) <= 1000);
    return new Solution().PathSum(root, target) ==
        CountFrom(root, target, 0L, new long[] { 0L });
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses tree types and helpers from this section"
open System
open System.Linq

let rec private size (node: TreeNode) =
    if isNull node then 0L
    else 1L + size node.left + size node.right

let private matches (starts: seq<int64>) (finish: int64) (target: int) =
    Linq.Enumerable.Count(starts, fun start -> finish - start = int64 target)

/// Each earlier prefix gives one possible start for a nonempty path ending here.
let rec private countFrom (node: TreeNode) (target: int) (before: int64) (starts: seq<int64>) =
    if isNull node then 0
    else
        let finish = before + int64 node.``val``
        let next = Linq.Enumerable.Append(starts, finish)
        matches starts finish target +
        countFrom node.left target finish next +
        countFrom node.right target finish next

[<Prove; NoThrow; NoOverflow>]
let CountPaths (root: TreeNode) (target: int) =
    Prove.Assume(Prove.IsTree(root, nameof root.left, nameof root.right))
    Prove.Assume(size root <= 1000L)
    Solution().PathSum(root, target) = countFrom root target 0L [| 0L |]
```

The two children receive the same sequence. The implementation shares a
mutable dictionary between them. To compare these representations the
verifier asks what any key `k` would return at each step.

| Point in the visit | Expected frequency of `k` |
| --- | --- |
| On entry | Number of copies of `k` in `starts` |
| Before each child | Entry count plus one if `k == end` |
| On return | Entry count |

A missing key counts as zero. For an arbitrary earlier value, the
verifier checks that the filter accepts it exactly when it equals the
lookup key. This accounts for repeated values. It checks the child
arguments, result arithmetic and restoration for an arbitrary subtree.
The node bound limits both the history length and the number of visits.

The [ancestor pair example](../../tests/csharp/BranchFrequencies.cs)
uses the same check to count pairs whose keys add to a target. It passes
the current key to the children and visits them in reverse order.
See [supported dictionary operations](../reference/linked-structures.md#branch-frequencies)
for resource assumptions and limits.

## Comparing traversal values

Suppose one tree is just a leaf with value 0. The other has a root with
value 1 and a single left child with value 0. Their preorder values are
`[0]` and `[1, 0]`. Their leaf values are both `[0]`.

Use `TreeValues` to specify the values you expect from a traversal.
The [preorder example](../../tests/csharp/TreeSequences.cs) checks the
array returned by one stack traversal. The following [C# spec](../../examples/algorithms/LeafSimilar/Proof.cs)
checks a method that compares two traversals. The [F# version](../../examples/algorithms/LeafSimilar/Proof.fs)
uses the same spec with a recursive implementation.

```csharp
static long Size(TreeNode? node) =>
    node == null ? 0L : 1L + Size(node.left) + Size(node.right);

[Prove, NoThrow, NoOverflow]
static bool CompareTraversals(TreeNode? a, TreeNode? b)
{
    Prove.Assume(Prove.IsTree(a, nameof(TreeNode.left), nameof(TreeNode.right)));
    Prove.Assume(Prove.IsTree(b, nameof(TreeNode.left), nameof(TreeNode.right)));
    long n = Size(a);
    Prove.Assume(n > 0);
    Prove.Assume(n <= 200);
    long m = Size(b);
    Prove.Assume(m > 0);
    Prove.Assume(m <= 200);
    return new Solution().LeafSimilar(a!, b!) ==
        Enumerable.SequenceEqual(
            Prove.TreeValues(a, nameof(TreeNode.val), TreeOrder.Leaves),
            Prove.TreeValues(b, nameof(TreeNode.val), TreeOrder.Leaves));
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses tree types and helpers from this section"
open System
open System.Linq

let rec private size (node: TreeNode) =
    if isNull node then 0L
    else 1L + size node.left + size node.right

[<Prove; NoThrow; NoOverflow>]
let CompareTraversals (a: TreeNode) (b: TreeNode) =
    Prove.Assume(Prove.IsTree(a, nameof a.left, nameof a.right))
    Prove.Assume(Prove.IsTree(b, nameof b.left, nameof b.right))
    let n = size a
    Prove.Assume(n > 0L)
    Prove.Assume(n <= 200L)
    let m = size b
    Prove.Assume(m > 0L)
    Prove.Assume(m <= 200L)
    Solution().LeafSimilar(a, b) =
        Linq.Enumerable.SequenceEqual(
            Prove.TreeValues(a, "val", TreeOrder.Leaves),
            Prove.TreeValues(b, "val", TreeOrder.Leaves))
```

For each combination of present children, the verifier checks what the
compiled code appends. A leaf contributes its own value. An internal
node contributes the left sequence followed by the right sequence.
C# pushes right first so that left comes off the stack first. F# calls
the visitor on the left before continuing with the right. Neither
implementation writes to a node, so the two trees can share nodes.

The verifier checks that the comparison rejects unequal lengths.
Given an equal prefix of length `i`, it must advance exactly when the
next two entries exist and match. Otherwise it must return whether
the prefix covers the whole sequence.

Try dropping the left child. The two trees above expose the bug because
the second traversal now produces an empty array. Reversing both leaf
sequences preserves equality, so a failure to prove the requested order
alone gives no counterexample. See the [supported operations and limits](../reference/linked-structures.md#ordered-tree-values).

## Reading a tree by level

Suppose a root holds 4 and its children hold 1 and 3. The snapshot
`Prove.TreeLevels(root, nameof(TreeNode.val))` gives `[[4], [1, 3]]`.
The same rows answer several questions.

| Question | Calculation | Answer |
| --- | --- | --- |
| What appears on the right? | Take the last value of each row. | `[4, 3]` |
| What appears on the left? | Take the first value of each row. | `[4, 1]` |
| Which level has the largest sum? | The sums are 4 and 4. Take the first maximum and count from one. | `1` |

The [F# view proof](../../examples/algorithms/RightSideView/Proof.fs) assumes
a tree with at most 100 nodes. Its final line compares the public result
with `levels.Select(fun row -> row.Last())` using `SequenceEqual`.
An empty tree has no rows, so the result must also be empty.

The [C# sum proof](../../examples/algorithms/MaxLevelSum/Proof.cs) requires
a nonempty tree and bounds the node values. It computes
`levels.Select(row => row.Sum()).ToArray()` and compares the public
result with `Array.IndexOf(sums, sums.Max()) + 1`. Changing the winner
on a tie would give 2 for the tree above.

Both solutions use a queue. Imagine that 1 has a child 8. Just before
processing 1 the queue contains `[1, 3]`. After processing 1 it contains
`[3, 8]`. Its length stayed the same, but only 3 belongs to this level.
The verifier checks that the inner loop stops after the original number
of parents. Each pop must append just that parent's non-null children in
the declared order. It also checks the emitted value or the running sum
and the decision to replace the winner. All these checks use the compiled
solution. The [supported loop forms](../reference/linked-structures.md#tree-traversals-with-a-queue)
include counting up and counting down.

## Strict in-order tree keys

In a binary search tree, smaller keys are on the left and larger keys are on the
right. If you visit the left subtree, then the node, then the right subtree, the
keys come out in increasing order. This is called an in-order traversal.

A typical validator doesn't work that way. It passes a lower and an upper bound
down the tree, as in the
[TreeBounds example](../../examples/algorithms/TreeBounds/Solution.cs):

```csharp
    public bool IsValidBST(TreeNode? root)
    {
        return Validate(root, long.MinValue, long.MaxValue);
    }

    private bool Validate(TreeNode? node, long low, long high)
    {
        if (node == null) return true;
        if (node.val <= low || node.val >= high) return false;

        return Validate(node.left, low, node.val)
            && Validate(node.right, node.val, high);
    }
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses tree types and helpers from this section"
    member private this.Validate(node: TreeNode, low: int64, high: int64) =
        if isNull node then true
        else
            let value = int64 node.``val``
            low < value && value < high &&
            this.Validate(node.left, low, value) && this.Validate(node.right, value, high)

    member this.IsValidBST(root: TreeNode) =
        this.Validate(root, System.Int64.MinValue, System.Int64.MaxValue)
```

The spec checks it against the traversal, which is an independent definition of
the same thing:

```csharp
[Prove, NoThrow]
static bool MatchesInOrder(TreeNode? root)
{
    Prove.Assume(Prove.IsTree(root, nameof(TreeNode.left), nameof(TreeNode.right)));
    bool expected = Prove.StrictlyIncreasingInOrder(root, nameof(TreeNode.val));
    return new Solution().IsValidBST(root) == expected;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses tree types and helpers from this section"
[<Prove; NoThrow>]
let matchesInOrder (root: TreeNode) =
    Prove.Assume(Prove.IsTree(root, nameof root.left, nameof root.right))
    let expected = Prove.StrictlyIncreasingInOrder(root, "val")
    Solution().IsValidBST(root) = expected
```

Only the tree shape is assumed. Trees with keys in the wrong order and trees with
duplicate keys are included, and the validator must reject them. The empty tree
qualifies as ordered. The marker reads the named signed integer field.

### Two mistakes this finds

**Forgetting a bound.** Let the root be 0 and its left child be −1. Give that
child a right child of 0:

```text
     0
    /
  -1
    \
     0
```

A validator that forgets the upper bound when moving right accepts this tree. The
traversal is `[-1, 0, 0]`, which isn't strictly increasing.

A counterexample prints this tree as `[0,-1,_,0,_,_,_]`, with `_` for null. The
order is preorder: the node first, then its left subtree, then its right subtree.

**An `int` limit as the starting bound.** Also check a tree with one node whose
key is `int.MinValue`. If the lower bound starts at `int.MinValue` and keys must
be larger than it, the validator rejects this valid tree. The example above
starts at `long.MinValue`, which is below every `int`.

### How the proof works

You can skip this section if you only want to write specs.

The prover summarizes a nonempty traversal with three facts: its first key, its
last key and whether it increases strictly. Combining two children with their
parent requires that:

- both children are ordered
- the last key on the left is less than the parent, if there is a left child
- the first key on the right is greater, if there is a right child

For the recursive helper, the prover checks a stronger claim, for any pair of
signed 64-bit bounds. The answer must be true exactly when a nonempty traversal
increases strictly and its first and last keys are both strictly between the
bounds. The prover checks the empty case, and then executes the compiled helper
with arbitrary summaries for the children. Every recursive call must go down the
tree. It checks the public method separately, including its initial bounds.

The proof assumes sufficient call stack and has no fixed depth limit.

See the [working and faulty implementations](../../tests/csharp/TreeOrder.cs)
and [supported tree predicates](../reference/linked-structures.md#tree-order-predicates).

## Searching an unordered tree

A read-only search can visit both children in either order. Compare its
answer with membership in the original set of keys. This
[spec](../../examples/algorithms/Holdout/Proof.cs) allows an empty tree,
duplicate values and any arrangement of keys.

```csharp
[Prove, NoThrow]
static bool CheckContainsTree(Tree? root, int key)
{
    Prove.Assume(Prove.IsTree(root, nameof(Tree.Left), nameof(Tree.Right)));
    var expected = Prove.TreeKeys(root, nameof(Tree.Key)).Contains(key);
    return ContainsTree(root, key) == expected;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses tree types and helpers from this section"
[<Prove; NoThrow>]
let checkContainsTree (root: Tree) key =
    Prove.Assume(Prove.IsTree(root, nameof root.Left, nameof root.Right))
    let expected = Prove.TreeKeys(root, nameof root.Key).Contains(key)
    containsTree root key = expected
```

For a nonempty tree, the key occurs at the root or in at least one child
subtree. Each direct recursive call has to descend to a child and keep
the requested key. The prover checks that the actual branches combine
the two child answers and the root comparison correctly. It assumes
sufficient stack space.

The [pruning example](../../tests/csharp/NodeInduction.cs) shows why
ordering matters. When the root is 0 and its left child is 1, a search
for 1 that only visits the right subtree can miss it.

## Preserving keys during a rotation

A left rotation promotes the right child. Its former left subtree belongs
between the two nodes in key order, so it becomes the old root's right
subtree. The smallest example that exposes a lost middle subtree has
three nodes.

```text
    0                  2
     \                /
      2      -->     0
     /                \
    1                  1
```

Both traversals must yield `0, 1, 2` in order. If the method clears the old
root's right link, the result still looks sorted but key 1 is missing.
The [spec](../../examples/algorithms/Transfer/Proof.cs) checks both strict
order and equality with the original key set.

```csharp
[Prove, NoThrow]
public static bool CheckPromoteRight(Tree? root)
{
    Prove.Assume(Prove.IsTree(root, nameof(Tree.L), nameof(Tree.R)));
    Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(Tree.Key)));
    var before = Prove.TreeKeys(root, nameof(Tree.Key));
    var result = PromoteRight(root);
    return Prove.StrictlyIncreasingInOrder(result, nameof(Tree.Key))
        && before.SetEquals(Prove.TreeKeys(result, nameof(Tree.Key)));
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses tree types and helpers from this section"
[<Prove; NoThrow>]
let checkPromoteRight (root: Tree) =
    Prove.Assume(Prove.IsTree(root, nameof root.L, nameof root.R))
    Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof root.Key))
    let before = Prove.TreeKeys(root, nameof root.Key)
    let result = promoteRight root
    Prove.StrictlyIncreasingInOrder(result, nameof root.Key) &&
        before.SetEquals(Prove.TreeKeys(result, nameof root.Key))
```

The claim covers empty trees and every finite input with strictly increasing
keys. It allows any resulting shape with those keys in order. Returning the
input unchanged would pass, so a caller that needs a specific new root or
a height guarantee needs a separate check.

The prover follows the compiled link reads and writes. An untouched
subtree stands for its entire sequence of keys. The first access to one
of its child fields splits the proof into the four combinations of absent
and present children. This also applies to a write that overwrites a
link without reading it. See the [supported code](../reference/linked-structures.md#ordered-tree-rotations)
and [single and double rotation tests](../../tests/node-traversal/TreeRewrites.cs).

## Searching and inserting keys

A one-node tree with key `0` tests two easy mistakes. Searching for `0`
must succeed even though both children are null. Inserting `0` must leave
just one occurrence. A set comparison alone would accept two copies.

The following [specs](../../examples/algorithms/Validation/Proof.cs) check the
[implementations](../../examples/algorithms/Validation/Algorithms.cs) on every
finite tree with strictly increasing in-order keys, including the empty tree.
They accept any signed 32-bit key.

```csharp
[Prove, NoThrow]
static bool CheckSearch(Tree? root, int key)
{
    Prove.Assume(Prove.IsTree(root, nameof(Tree.Left), nameof(Tree.Right)));
    Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(Tree.Key)));
    var expected = Prove.TreeKeys(root, nameof(Tree.Key)).Contains(key);
    return Search(root, key) == expected;
}

[Prove, NoThrow]
static bool CheckInsert(Tree? root, int key)
{
    Prove.Assume(Prove.IsTree(root, nameof(Tree.Left), nameof(Tree.Right)));
    Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(Tree.Key)));
    var expected = Prove.TreeKeys(root, nameof(Tree.Key));
    expected.Add(key);
    var result = Insert(root, key);
    return Prove.StrictlyIncreasingInOrder(result, nameof(Tree.Key))
        && expected.SetEquals(Prove.TreeKeys(result, nameof(Tree.Key)));
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses tree types and helpers from this section"
[<Prove; NoThrow>]
let checkSearch (root: Tree) key =
    Prove.Assume(Prove.IsTree(root, nameof root.Left, nameof root.Right))
    Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof root.Key))
    let expected = Prove.TreeKeys(root, nameof root.Key).Contains(key)
    search root key = expected

[<Prove; NoThrow>]
let checkInsert (root: Tree) key =
    Prove.Assume(Prove.IsTree(root, nameof root.Left, nameof root.Right))
    Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof root.Key))
    let expected = Prove.TreeKeys(root, nameof root.Key)
    expected.Add(key) |> ignore
    let result = insert root key
    Prove.StrictlyIncreasingInOrder(result, nameof root.Key) &&
        expected.SetEquals(Prove.TreeKeys(result, nameof root.Key))
```

For search, each iteration must either give the right answer or enter a
smaller subtree that contains the requested key exactly when the current
tree does. A branch can discard the right subtree when the key is smaller
than the root because all keys on the right are greater than the root.

If search returns a node, keep the membership check before the call.
The [C# proof](../../examples/algorithms/SearchBST/Proof.cs) ends with
`result == null ? !present : present && result.val == key`.
The [F# proof](../../examples/algorithms/SearchBST/Proof.fs) uses
`obj.ReferenceEquals(result, null)` for the same case split. A successful
search returns the current cursor. The tree has strictly increasing keys,
so no other input node can match.

For insertion, the prover checks the empty tree first. A fresh leaf starts
with null children and a zero key. The prover follows the assignments in
the object initializer. For a nonempty tree, induction lets each recursive
call on an original child add the requested key to that child's set.
The prover checks strict order across both child links and checks membership
of an arbitrary integer in the entire result. The proof assumes sufficient
stack and successful allocation.

See the [supported code shapes](../reference/linked-structures.md#ordered-tree-updates)
and [additional examples](../../tests/csharp/TreeLookups.cs).

## Removing a key from a binary search tree

After you delete a key, every other key should still be there, in order. Here is
the usual method, from the
[TreeRemove example](../../examples/algorithms/TreeRemove/Solution.cs):

```csharp
    public TreeNode? DeleteNode(TreeNode? root, int key)
    {
        if (root == null) return null;

        if (key < root.val)
            root.left = DeleteNode(root.left, key);
        else if (key > root.val)
            root.right = DeleteNode(root.right, key);
        else
        {
            if (root.left == null) return root.right;
            if (root.right == null) return root.left;

            var successor = root.right;
            while (successor.left != null)
                successor = successor.left;

            root.val = successor.val;
            root.right = DeleteNode(root.right, successor.val);
        }

        return root;
    }
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses tree types and helpers from this section"
    member this.DeleteNode(root: TreeNode, key: int) : TreeNode =
        if isNull root then null
        elif key < root.``val`` then
            root.left <- this.DeleteNode(root.left, key)
            root
        elif key > root.``val`` then
            root.right <- this.DeleteNode(root.right, key)
            root
        elif isNull root.left then root.right
        elif isNull root.right then root.left
        else
            let mutable successor = root.right
            while not (isNull successor.left) do
                successor <- successor.left
            root.``val`` <- successor.``val``
            root.right <- this.DeleteNode(root.right, successor.``val``)
            root
```

When the node to delete has two children, the method copies the next larger key,
the **successor**, into the node. It then deletes the successor from the right
subtree.

In the spec, assume a finite tree with strictly increasing in-order keys. Save the
set of keys before the call, remove the requested key from that set, and compare
it with the returned tree:

```csharp
[Prove, NoThrow]
static bool PreservesOtherKeys(TreeNode? root, int key)
{
    Prove.Assume(Prove.IsTree(root, nameof(TreeNode.left), nameof(TreeNode.right)));
    Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(TreeNode.val)));
    var expected = Prove.TreeKeys(root, nameof(TreeNode.val));
    expected.Remove(key);
    var result = new Solution().DeleteNode(root, key);
    return Prove.StrictlyIncreasingInOrder(result, nameof(TreeNode.val))
        && expected.SetEquals(Prove.TreeKeys(result, nameof(TreeNode.val)));
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses tree types and helpers from this section"
[<Prove; NoThrow>]
let preservesOtherKeys (root: TreeNode) key =
    Prove.Assume(Prove.IsTree(root, nameof root.left, nameof root.right))
    Prove.Assume(Prove.StrictlyIncreasingInOrder(root, "val"))
    let expected = Prove.TreeKeys(root, "val")
    expected.Remove(key) |> ignore
    let result = Solution().DeleteNode(root, key)
    Prove.StrictlyIncreasingInOrder(result, "val") &&
        expected.SetEquals(Prove.TreeKeys(result, "val"))
```

- You can request any signed integer. If the key isn't in the tree, the set must
  stay unchanged.
- The spec leaves open the final shape and the choice of which node to unlink. A
  method may copy the successor, or the next smaller key (the **predecessor**),
  into the original node.
- Strict ordering excludes duplicates, which a set comparison alone would miss.

The next example shows why the last point matters. Delete 0 from a root with
children −1 and 1. Suppose the method copies 1 into the root, and then tries to
delete 0 from the right subtree instead of 1. The result visits `[-1, 1, 1]`. The
set {−1, 1} is correct, but strict ordering fails:

```text
preorder [0,-1,_,_,1,_,_], remove 0: expected [-1,1], returned [-1,1,1] in order
```

### How the prover checks a removal

You can skip this section unless a proof is left open.

The prover chooses an arbitrary signed integer as a probe and asks whether it is
in the tree before and after. Since the probe can be any integer, the answer
covers the whole set. For each nonempty child subtree, it tracks the minimum, the
maximum and whether the probe is present.

A recursive call on a child can only affect that subtree. By induction, the
returned subtree contains the probe exactly when both of these are true:

- the probe was present before the call
- the probe differs from the key passed to that call

The prover checks this rule again at every return of the caller. It also checks
the order of every retained key relative to the updated root, and it excludes
repeated subtrees.

The [ownership rules](linked-lists.md#ownership-across-recursive-calls) for lists
apply here too, and they allow updates on both children. A later call can take the
returned subtree, even when deleting a key may have emptied it. Reusing a saved
pointer to the original child leaves the proof open.

A variable that repeatedly follows left children stays in a part of the tree with
the same minimum key, and moves into a smaller subtree at every step. When the
next link is null, it is at that minimum. Following right children gives the
maximum in the same way. The proof checks the compiled loop condition and the
update.

See the [successor and predecessor implementations and faulty cases](../../tests/csharp/TreeSets.cs)
and [supported updates](../reference/linked-structures.md#ordered-tree-updates).
