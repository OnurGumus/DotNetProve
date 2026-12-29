# 872. Leaf-Similar Trees

**Proved at 32 and 64 bits** · [Level 4 · Structures and histories](learning-path.md#level-4) · [Problem](https://leetcode.com/problems/leaf-similar-trees/)

Two roots can differ while both trees have leaves 2 then 3. Reversing those leaves changes the answer.

[C# solution](../../examples/algorithms/LeafSimilar/Solution.cs) · [C# proof](../../examples/algorithms/LeafSimilar/Proof.cs) · [F# solution](../../examples/algorithms/LeafSimilar/Solution.fs) · [F# proof](../../examples/algorithms/LeafSimilar/Proof.fs) · [Runtime tests](../../examples/algorithms/LeafSimilar/Program.cs)

- **Inputs** — Two trees of 1–200 nodes each. Leaf values can be any signed integers.
- **Checked by** `CompareTraversals` — The decision compares the complete leaf sequences, including order, multiplicity and length.
- **Model** — A left-to-right traversal supplies the reference leaf values.
- **Limit** — Interior values and differences in tree shape do not affect the comparison.
- **Mutation** — Skip a left subtree or visit the right subtree twice. A leftmost leaf goes missing.

<!-- paired source -->

## How the proof works

A single internal node inserted above a leaf can change the shape without changing the leaf sequence. Traverse left before right and emit a value only when neither child exists. Pushing right first on a stack achieves the same order. The comparison checks every position, including duplicates, and rejects a shorter matching prefix.

The traversal argument uses induction on the number of unvisited nodes. The stack represents the leaf sequences still to emit, from top to bottom. Popping a leaf emits its value once. Popping an internal node replaces its sequence with the left and right sequences in that order. The total number of unvisited nodes drops by one.

[`CompareTraversals`](../topics/binary-trees.md#comparing-traversal-values) checks the public method on two trees of 1 to 200 nodes each. They may share nodes. The verifier checks the size function, both traversals and the comparison loop. The proof assumes successful allocation and enough stack for recursion. `LeafOrder` also checks the comparison on arbitrary arrays of up to 200 elements.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `CompareTraversals` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py LeafSimilar
python3 examples/algorithms/check.py --fsharp LeafSimilar
python3 -B examples/algorithms/check-steps.py --only LeafSimilar
```

[Learning path](learning-path.md#level-4) · [Study plan](study-plan.md)
