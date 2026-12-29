# 199. Binary Tree Right Side View

**Proved at 32 and 64 bits** · [Level 4 · Structures and histories](learning-path.md#level-4) · [Problem](https://leetcode.com/problems/binary-tree-right-side-view/)

A root 1 with children 2 and 3 shows `[1, 3]` from the right. The final position in each level matters.

[C# solution](../../examples/algorithms/RightSideView/Solution.cs) · [C# proof](../../examples/algorithms/RightSideView/Proof.cs) · [F# solution](../../examples/algorithms/RightSideView/Solution.fs) · [F# proof](../../examples/algorithms/RightSideView/Proof.fs) · [Runtime tests](../../examples/algorithms/RightSideView/Program.cs)

- **Inputs** — A binary tree of at most 100 nodes, possibly empty, with arbitrary signed values.
- **Checked by** `LastAtEachDepth` — The output contains the last value on every level in top-to-bottom order.
- **Model** — The reference groups nodes by depth and orders each level from left to right.
- **Limit** — The output compares values only. Equal-valued nodes cannot be distinguished by the result.
- **Mutation** — Enqueue the right child first. The left child becomes the final node on that level.

<!-- paired source -->

## How the proof works

[`LastAtEachDepth`](../topics/binary-trees.md#reading-a-tree-by-level) compares the complete public result with the last value in each row of `TreeLevels`. The proof covers empty trees and all trees of up to 100 nodes, including repeated values.

At the start of a level the FIFO queue lists precisely its nodes in left-to-right order. This holds initially for a singleton root. A null root never enters the queue and yields an empty list.

Freeze the width. After *i* removals the queue contains the remaining parents followed by the children of the first *i* parents. `LevelBoundary` checks that a pop shifts every surviving position by one, preserves which segment it belongs to, and leaves only children exactly at the visible position. Enqueuing each nonnull left child before its right sibling preserves the order within a family. FIFO preserves the order between families. Thus the next iteration begins with precisely the next level. `RightmostPosition` checks that the last parent qualifies and none to its left can qualify. The sole appended value per level gives the view. Each node enters and leaves once.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `LastAtEachDepth` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py RightSideView
python3 examples/algorithms/check.py --fsharp RightSideView
python3 -B examples/algorithms/check-steps.py --only RightSideView
```

[Learning path](learning-path.md#level-4) · [Study plan](study-plan.md)
