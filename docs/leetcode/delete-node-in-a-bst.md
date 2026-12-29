# 450. Delete Node in a BST

**Proved at 32 and 64 bits** · [Level 4 · Structures and histories](learning-path.md#level-4) · Binary search tree · [Problem](https://leetcode.com/problems/delete-node-in-a-bst/)

If a root with key 8 has children 3 and 12, either child can become the root
when we remove 8. How can one check accept both valid shapes?

[C# solution](../../examples/algorithms/TreeRemove/Solution.cs) · [C# proof](../../examples/algorithms/TreeRemove/Proof.cs) · [F# solution](../../examples/algorithms/TreeRemove/Solution.fs) · [F# proof](../../examples/algorithms/TreeRemove/Proof.fs) · [Runtime tests](../../examples/algorithms/TreeRemove/Program.cs)

- **Inputs** — Any finite binary search tree with strictly increasing in-order keys, including null. The requested key may be absent.
- **Checked by** `PreservesOtherKeys` — The remaining keys equal the original set minus the requested key and still have strict search order.
- **Model** — A set snapshot and an independent order check permit multiple valid tree shapes.
- **Limit** — Key equality leaves node identity and balancing unspecified. Recursion needs sufficient stack.
- **Mutation** — Return an empty tree whenever the left child is absent. Removing a node with only a right child then loses its child too.

<!-- paired source -->

## Keep the keys and their order

```csharp
var expected = Prove.TreeKeys(root, nameof(TreeNode.val));
expected.Remove(key);
var result = new Solution().DeleteNode(root, key);
return Prove.StrictlyIncreasingInOrder(result, nameof(TreeNode.val))
    && expected.SetEquals(Prove.TreeKeys(result, nameof(TreeNode.val)));
```

`PreservesOtherKeys` saves the original keys in a set, then removes the requested
key from that set. A missing key leaves the expected contents unchanged.
The two parts of the return expression catch different mistakes.

| In-order traversal after deleting 8 | Strict order | Exact key set |
| --- | --- | --- |
| 3, 12 | Pass | Pass |
| 12 | Pass | Fail |
| 3, 12, 12 | Fail | Pass |

In-order traversal visits the left subtree, the root and then the right
subtree. Strict increase enforces the search order and excludes duplicates.

## Follow the two-child case

```csharp
var successor = root.right;
while (successor.left != null)
    successor = successor.left;

root.val = successor.val;
root.right = DeleteNode(root.right, successor.val);
```

The leftmost node of the right subtree supplies its smallest key.
Copying that key preserves the boundary with the left subtree. The recursive
call removes the old copy. Omitting it produces the third row of the table.

The proof starts with a finite tree with no shared children, strictly increasing
in-order keys and any integer search key. It includes the empty tree and
assumes sufficient stack for recursion. The specification allows different
shapes and makes no promise about which objects survive.

## Run it

```sh
python3 examples/algorithms/check.py TreeRemove
python3 examples/algorithms/check.py --fsharp TreeRemove
```

```text
TreeRemove proved at 32, 64 bits — PreservesOtherKeys
```

[Setup](index.md#run-a-proof) · [How removal is checked](../topics/binary-trees.md#how-the-prover-checks-a-removal)

The edit must refute `PreservesOtherKeys` in both languages at 32 and 64 bits.

```sh
python3 -B examples/algorithms/check-steps.py --only TreeRemove
```

[Learning path](learning-path.md#level-4) · [Study plan](study-plan.md)
