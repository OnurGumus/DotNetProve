# 1372. Longest ZigZag Path in a Binary Tree

**Proved at 32 and 64 bits** · [Level 4 · Structures and histories](learning-path.md#level-4) · [Problem](https://leetcode.com/problems/longest-zigzag-path-in-a-binary-tree/)

A left edge followed by a right edge makes a zigzag of length 2. Two consecutive left edges only give 1.

<!-- paired source -->

[C# solution](../../examples/algorithms/LongestZigZag/Solution.cs) · [C# proof](../../examples/algorithms/LongestZigZag/Proof.cs) · [F# solution](../../examples/algorithms/LongestZigZag/Solution.fs) · [F# proof](../../examples/algorithms/LongestZigZag/Proof.fs) · [Runtime tests](../../examples/algorithms/LongestZigZag/Program.cs)

## What the proof covers

- **Claim** (`LongestAlternatingPath`): The result is the maximum number of edges in a path that alternates child directions.
- **Inputs**: A binary tree of 1–50,000 nodes. Values do not affect the answer.
- **How it checks**: A path may start at any node and take either direction first.
- **Keep in mind**: A single node contributes zero edges. The claim gives a length without selecting a path.

## How the proof works

For a path with directions left, left, right, the longest alternating
suffix has two edges. A left edge extends a path ending in a right edge
and resets the right-edge length to zero. A right edge does the reverse.
Zero lets a new path start at any node.

`AlternatingExtension` checks the one-edge bound.
[`LongestAlternatingPath`](../topics/binary-trees.md#comparing-a-stack-traversal-with-recursion)
compares the public method with a recursive maximum over all endpoints.
The proof covers every nonempty binary tree of up to 50,000 nodes. If a
left edge extends the previous left-edge length, two consecutive left
edges give 2 when the longest alternating path has only one edge.

## Check the example

[Set up DotNetProve](index.md#run-a-proof), then check both languages.

```sh
dotnet prove example LongestZigZag
```

## Try a mistake

Extend the same direction twice. The continuation must switch direction at the child.

The edit must refute `LongestAlternatingPath` in both languages at 32 and 64 bits.

```sh
dotnet prove example LongestZigZag --mistake
```

[Learning path](learning-path.md#level-4) · [Study plan](study-plan.md)
