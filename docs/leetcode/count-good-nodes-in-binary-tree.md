# 1448. Count Good Nodes in Binary Tree

**Proved at 32 and 64 bits** · [Level 4 · Structures and histories](learning-path.md#level-4) · [Problem](https://leetcode.com/problems/count-good-nodes-in-binary-tree/)

On a path from 5 down to 3, only 5 qualifies. The child must remember the largest ancestor.

<!-- paired source -->

[C# solution](../../examples/algorithms/GoodNodes/Solution.cs) · [C# proof](../../examples/algorithms/GoodNodes/Proof.cs) · [F# solution](../../examples/algorithms/GoodNodes/Solution.fs) · [F# proof](../../examples/algorithms/GoodNodes/Proof.fs) · [Runtime tests](../../examples/algorithms/GoodNodes/Program.cs)

## What the proof covers

- **Claim** (`CountMatchesPaths`): The count includes exactly the nodes at least as large as every ancestor.
- **Inputs**: A binary tree of 1–100,000 nodes with unrestricted signed values.
- **How it checks**: The reference tracks the path to each node. A tie with the path maximum qualifies.
- **Keep in mind**: The comparison requires a unique root path and sufficient traversal storage.

## How the proof works

On a path `3 → 1 → 3`, both 3s count. Pass the maximum of the current value and all ancestors to each child. The current value equals that maximum exactly when it qualifies. Giving each pending branch its own maximum prevents a large value on the left from hiding good nodes on the right.

`AncestorThreshold` checks how equality affects the path maximum.
[`CountMatchesPaths`](../topics/binary-trees.md#comparing-a-stack-traversal-with-recursion)
compares the public method with a recursive count on every nonempty binary
tree of up to 100,000 nodes. Values may be any signed 32-bit integers.
The root counts even if its value is the smallest integer. If the left child
of 3 is 1, passing the old maximum to that child would count both nodes.
The verifier finds that error on a two-node tree.

## Check the example

[Set up DotNetProve](index.md#run-a-proof), then check both languages.

```sh
dotnet prove example GoodNodes
```

## Try a mistake

Pass the old maximum into the left branch. A left child can incorrectly qualify below its parent.

The edit must refute `CountMatchesPaths` in both languages at 32 and 64 bits.

```sh
dotnet prove example GoodNodes --mistake
```

[Learning path](learning-path.md#level-4) · [Study plan](study-plan.md)
