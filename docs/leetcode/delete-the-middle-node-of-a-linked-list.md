# 2095. Delete the Middle Node of a Linked List

**Proved at 32 and 64 bits** · [Level 4 · Structures and histories](learning-path.md#level-4) · [Problem](https://leetcode.com/problems/delete-the-middle-node-of-a-linked-list/)

For nodes `A → B → C`, deleting B must leave A linked to the original C.

<!-- paired source -->

[C# solution](../../examples/algorithms/DeleteMiddle/Solution.cs) · [C# proof](../../examples/algorithms/DeleteMiddle/Proof.cs) · [F# solution](../../examples/algorithms/DeleteMiddle/Solution.fs) · [F# proof](../../examples/algorithms/DeleteMiddle/Proof.fs) · [Runtime tests](../../examples/algorithms/DeleteMiddle/Program.cs)

## What the proof covers

- **Claim** (`RemovesExactlyMiddle`): All original nodes except the one at zero-based index ⌊n/2⌋ remain in order.
- **Inputs**: Any finite acyclic chain, including the empty chain and repeated values.
- **How it checks**: The reference takes two slices of the original node identities. For even lengths it omits the later middle.
- **Keep in mind**: The comparison concerns the returned chain. It imposes no cleanup requirement on the detached node.

## How the proof works

For five nodes, removing position 2 requires editing position 1. Give the fast pointer a lead of two nodes. The slow pointer advances once per complete pair in the remaining suffix. For every length of at least two, this is exactly one position before the later middle. A singleton has no predecessor and returns null. The tests compare original objects, including repeated values.

**Checked by `RemovesExactlyMiddle`** — Split the original snapshot at `n / 2`. Keep the prefix, skip the first node of the suffix, then join the two pieces. Comparing objects catches a solution that deletes the wrong copy of a repeated value.

## Check the example

[Set up DotNetProve](index.md#run-a-proof), then check both languages.

```sh
dotnet prove example DeleteMiddle
```

## Try a mistake

Cut off the whole suffix after A. The surviving C becomes unreachable.

The edit must refute `RemovesExactlyMiddle` in both languages at 32 and 64 bits.

```sh
dotnet prove example DeleteMiddle --mistake
```

[Learning path](learning-path.md#level-4) · [Study plan](study-plan.md)
