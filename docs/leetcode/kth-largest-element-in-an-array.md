# 215. Kth Largest Element in an Array

**Proved at 32 and 64 bits** · [Level 3 · Optimality and choices](learning-path.md#level-3) · [Problem](https://leetcode.com/problems/kth-largest-element-in-an-array/)

In `[5, 5, 2]`, the second largest value is 5. Both occurrences count toward its rank.

[C# solution](../../examples/algorithms/KthLargest/Solution.cs) · [C# proof](../../examples/algorithms/KthLargest/Proof.cs) · [F# solution](../../examples/algorithms/KthLargest/Solution.fs) · [F# proof](../../examples/algorithms/KthLargest/Proof.fs) · [Runtime tests](../../examples/algorithms/KthLargest/Program.cs)

- **Inputs** — 1–100,000 entries in −10,000…10,000 and a rank k from one through the length.
- **Checked by** `ThresholdRank` — Fewer than k entries exceed the answer and at least k reach it.
- **Model** — Counting positions gives duplicate values separate ranks.
- **Limit** — The claim concerns the value at that rank. It does not select a particular occurrence.
- **Mutation** — Require more than k eligible values. A threshold with exactly k values is rejected.

<!-- paired source -->

## How the proof works

For `[5, 5, 1]` and rank 2, two entries reach 5 but none reaches 6. Count entries strictly above `mid - 1`. A threshold with at least k hits is feasible, as is every lower threshold. Maintain a feasible low and an infeasible high until adjacent. This takes at most 15 passes over the allowed value range and leaves the input unchanged.

**Checked by `ThresholdRank`** — Suppose the result is `v`. Fewer than k entries exceed `v`, but at least k exceed `v - 1`. This also forces `v` to occur in the input. The prover checks the count loop against the number of matching positions. It checks both bounds after either update and proves that the distance between them decreases.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

For `FindKthLargest([5, 5, 2], 2)`, the runtime exercise requires `5` from the original and `2` from the edited copy in both languages.

```sh
python3 examples/algorithms/check.py KthLargest
python3 examples/algorithms/check.py --fsharp KthLargest
python3 -B examples/algorithms/check-steps.py --only KthLargest
```

[Learning path](learning-path.md#level-3) · [Study plan](study-plan.md)
