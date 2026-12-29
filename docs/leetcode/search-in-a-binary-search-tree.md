# 700. Search in a Binary Search Tree

**Proved at 32 and 64 bits** · [Level 4 · Structures and histories](learning-path.md#level-4) · [Problem](https://leetcode.com/problems/search-in-a-binary-search-tree/)

Searching for 2 below root 4 must return the existing node holding 2, including its children.

[C# solution](../../examples/algorithms/SearchBST/Solution.cs) · [C# proof](../../examples/algorithms/SearchBST/Proof.cs) · [F# solution](../../examples/algorithms/SearchBST/Solution.fs) · [F# proof](../../examples/algorithms/SearchBST/Proof.fs) · [Runtime tests](../../examples/algorithms/SearchBST/Program.cs)

- **Inputs** — Any finite binary search tree with strictly increasing in-order keys, including null. Keys may be any signed integers.
- **Checked by** `FindsOriginalNode` — A miss means the key was absent. A hit returns the node bearing the requested key.
- **Model** — The key snapshot establishes membership. Read-only descent through original children and unique keys identify the node.
- **Limit** — Duplicate keys or shared children invalidate the tree model.
- **Mutation** — Reverse the branch test. A smaller key is sought in the right subtree.

<!-- paired source -->

## How the proof works

A search for 4 below a root of 7 can discard the entire right subtree. The prover checks that every continuing branch enters a strict child and preserves membership of the requested key. That descent terminates on a finite tree.

`FindsOriginalNode` snapshots the keys before the call. A null answer requires absence. A hit requires presence and the requested key on the returned object. Strict ordering gives uniqueness, and the traversal cannot allocate a replacement or change the tree. In the regression test, returning the original root on a hit fails on a root of −1 with a right child of 0.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `FindsOriginalNode` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py SearchBST
python3 examples/algorithms/check.py --fsharp SearchBST
python3 -B examples/algorithms/check-steps.py --only SearchBST
```

[Learning path](learning-path.md#level-4) · [Study plan](study-plan.md)
