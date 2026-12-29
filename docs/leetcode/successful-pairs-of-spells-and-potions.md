# 2300. Successful Pairs of Spells and Potions

**Proved at 32 and 64 bits** · [Level 3 · Optimality and choices](learning-path.md#level-3) · [Problem](https://leetcode.com/problems/successful-pairs-of-spells-and-potions/)

A spell of 2 and potions `[2, 3, 4]` give two successes at threshold 6. Equality counts.

[C# solution](../../examples/algorithms/SuccessfulPairs/Solution.cs) · [C# proof](../../examples/algorithms/SuccessfulPairs/Proof.cs) · [F# solution](../../examples/algorithms/SuccessfulPairs/Solution.fs) · [F# proof](../../examples/algorithms/SuccessfulPairs/Proof.fs) · [Runtime tests](../../examples/algorithms/SuccessfulPairs/Program.cs)

- **Inputs** — Each array has 1–100,000 entries. The observed spell is 1–100,000 and the target is 1–10¹⁰. Even negative potions are allowed.
- **Checked by** `EveryPair` — Every output slot counts qualifying potion occurrences for that spell, including ties at the target.
- **Model** — The sort model tracks the rank of each occurrence. Products use 64-bit arithmetic. The arrays may coincide.
- **Limit** — A positive spell is needed for qualifying potions to occupy a sorted suffix.
- **Mutation** — Require the product to exceed the threshold. The potion of strength 3 stops qualifying.

<!-- paired source -->

## How the proof works

Take spell 3, potions [2, 4, 1, 2] and target 6. In the sorted array [1, 2, 2, 4] the two original twos occupy positions 1 and 2. The last three positions qualify. Counting distinct values would miss a pair.

`EveryPair` calls the public method on the original arrays. Each length is between 1 and 100,000 and the target is between 1 and 10,000,000,000. Pick any spell index j and potion index k. Only the observed spell needs the problem's bound of 1 to 100,000. The proof allows every signed 32-bit potion value.

Before the call, the spec records [the sorted position](../reference/arrays-and-spans.md#tracking-an-occurrence-through-sorting) of potion k and computes whether its product reaches the target. After the call it checks the result length and the count at j. The original pair must qualify exactly when its position belongs to the last `count` slots. Each occurrence has its own slot, so this proves the count even when all or none qualify.

The verifier checks the copy, the output loop and the [binary search boundary](../topics/loops.md#checking-a-binary-search-boundary) using the framework sorting contract. It considers both distinct and shared input arrays. `SharedInputs` checks a small example with the same array [2, 1] in both roles and target 2. Returning [1, 2] would lose the spell order. `SuffixBoundary` and `IncreasingProducts` check the search and arithmetic separately.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `SharedInputs` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py SuccessfulPairs
python3 examples/algorithms/check.py --fsharp SuccessfulPairs
python3 -B examples/algorithms/check-steps.py --only SuccessfulPairs
```

[Learning path](learning-path.md#level-3) · [Study plan](study-plan.md)
