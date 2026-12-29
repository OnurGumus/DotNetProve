# 1161. Maximum Level Sum of a Binary Tree

**Proved at 32 and 64 bits** · [Level 4 · Structures and histories](learning-path.md#level-4) · [Problem](https://leetcode.com/problems/maximum-level-sum-of-a-binary-tree/)

A root 3 and children 1 and 2 tie on level sums. The shallower level wins, so return 1.

[C# solution](../../examples/algorithms/MaxLevelSum/Solution.cs) · [C# proof](../../examples/algorithms/MaxLevelSum/Proof.cs) · [F# solution](../../examples/algorithms/MaxLevelSum/Solution.fs) · [F# proof](../../examples/algorithms/MaxLevelSum/Proof.fs) · [Runtime tests](../../examples/algorithms/MaxLevelSum/Program.cs)

- **Inputs** — 1–10,000 nodes with values in −100,000…100,000.
- **Checked by** `FirstHighestTotal` — The answer is the smallest one-based level number attaining the maximum level sum.
- **Model** — The reference groups values by depth. The node and magnitude bounds keep each sum within a signed integer.
- **Limit** — An empty tree has no winning level and is excluded.
- **Mutation** — Replace the best level on equality. The tied second level steals the answer.

<!-- paired source -->

## How the proof works

[`FirstHighestTotal`](../topics/binary-trees.md#reading-a-tree-by-level) checks the public method against the first index of the largest row sum plus one. It covers nonempty trees of up to 10,000 nodes with each value between −100,000 and 100,000 inclusive.

The queue starts with the root. Each inner loop takes exactly the width measured before any children were added. Its first *i* pops remove the first *i* parents of that level. Appended children wait behind all remaining parents, and every child has one parent. At the frozen width the queue is therefore exactly the next level. A finite tree eventually exhausts this queue.

`LevelTotal` checks that each addition agrees with wide arithmetic and preserves the bound of 100,000 times the number of nodes processed. The zero initial sum and 10,000-node limit keep every real total above the initial sentinel, even if every value is negative. The counter increments before the first comparison, so the root is level one. `WinnerIndex` checks initialization and the one-based replacement rule. `EarliestPeak` compares a replacement against an arbitrary earlier contender. Strict improvement replaces the winner, while equality keeps the smaller index. Induction over completed levels yields the earliest maximum.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `FirstHighestTotal` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py MaxLevelSum
python3 examples/algorithms/check.py --fsharp MaxLevelSum
python3 -B examples/algorithms/check-steps.py --only MaxLevelSum
```

[Learning path](learning-path.md#level-4) · [Study plan](study-plan.md)
