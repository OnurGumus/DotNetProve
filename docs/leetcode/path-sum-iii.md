# 437. Path Sum III

**Proved at 32 and 64 bits** · [Level 4 · Structures and histories](learning-path.md#level-4) · [Problem](https://leetcode.com/problems/path-sum-iii/)

A zero root and two zero children give five downward paths summing to zero. No path can cross between siblings.

[C# solution](../../examples/algorithms/PathSum/Solution.cs) · [C# proof](../../examples/algorithms/PathSum/Proof.cs) · [F# solution](../../examples/algorithms/PathSum/Solution.fs) · [F# proof](../../examples/algorithms/PathSum/Proof.fs) · [Runtime tests](../../examples/algorithms/PathSum/Program.cs)

- **Inputs** — A binary tree with up to 1,000 nodes, including null. Values and target may be signed integers.
- **Checked by** `CountPaths` — The answer counts every nonempty downward path whose sum equals the target.
- **Model** — A 64-bit prefix sum and the earlier sums on the current branch distinguish different starts, even when sums repeat.
- **Limit** — Paths may start below the root but cannot cross from one branch to another.
- **Mutation** — Increment the departing prefix count. Stale paths inflate the answer from five to seven.

<!-- paired source -->

## How the proof works

A three-node chain of zeroes has six paths of sum zero. To keep equal sums at different depths distinct, count their occurrences. At entry to a node each dictionary lookup equals the number of matching prefixes strictly above the node, including the empty prefix seeded once at zero. An absent key and a stored zero have the same meaning.

`PathDifference` checks the subtraction that identifies a matching start. Look up the required prefix before adding this node, so the empty path is excluded. `BranchScope` checks the actual dictionary updates at an arbitrary key, including the key being updated. Entering adds one occurrence of the current prefix. Leaving removes it and restores every lookup.

[`CountPaths`](../topics/binary-trees.md#counting-matches-along-a-branch) compares the public method with a recursive specification that counts matching starts in an immutable sequence. The verifier checks the zero seed, the lookup, the arguments and dictionary at each child call, the sum of the three counts and the restored frequencies. The induction covers the empty tree and trees of up to 1,000 nodes, with arbitrary signed 32-bit keys and targets. It assumes successful allocation and enough space for recursion.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `CountPaths` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py PathSum
python3 examples/algorithms/check.py --fsharp PathSum
python3 -B examples/algorithms/check-steps.py --only PathSum
```

[Learning path](learning-path.md#level-4) · [Study plan](study-plan.md)
