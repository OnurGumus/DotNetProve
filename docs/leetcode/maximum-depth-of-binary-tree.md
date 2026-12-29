# 104. Maximum Depth of Binary Tree

**Proved at 32 and 64 bits** · [Level 4 · Structures and histories](learning-path.md#level-4) · [Problem](https://leetcode.com/problems/maximum-depth-of-binary-tree/)

A root with just a right child has depth 2. The empty left subtree contributes zero.

[C# solution](../../examples/algorithms/MaxDepth/Solution.cs) · [C# proof](../../examples/algorithms/MaxDepth/Proof.cs) · [F# solution](../../examples/algorithms/MaxDepth/Solution.fs) · [F# proof](../../examples/algorithms/MaxDepth/Proof.fs) · [Runtime tests](../../examples/algorithms/MaxDepth/Program.cs)

- **Inputs** — Finite binary trees of depth at most 10,000, including null. This covers the 10,000-node limit.
- **Checked by** `DepthMatchesLongestPath` — The result equals the longest root-to-leaf path in nodes, with zero for the empty tree.
- **Model** — The reference compares both child paths after accounting for the root.
- **Limit** — Recursive calls require sufficient stack even for a one-sided tree.
- **Mutation** — Measure the left subtree twice. The right child disappears from the depth.

<!-- paired source -->

## How the proof works

An empty tree contributes zero. A nonempty path visits the current node and continues into at most one child. By induction, one of those children supplies a path as long as its computed height. Adding one to the larger height therefore gives an attainable upper bound. A leaf has height one. The recursive code needs enough call stack for the tree height.

`LongestExtension` checks the arithmetic on two child heights. [`DepthMatchesLongestPath`](../topics/binary-trees.md#comparing-two-recursive-tree-queries) checks the public method, including which child each call visits. Its separate reference extends each path by one before comparing the two lengths. The spec allows every finite binary tree with at most 10,000 levels. This covers the problem's limit of 10,000 nodes.

For a root with only a right leaf, reading the left child twice returns one instead of two. The arithmetic check still passes. The public method check catches the mistake.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `DepthMatchesLongestPath` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py MaxDepth
python3 examples/algorithms/check.py --fsharp MaxDepth
python3 -B examples/algorithms/check-steps.py --only MaxDepth
```

[Learning path](learning-path.md#level-4) · [Study plan](study-plan.md)
