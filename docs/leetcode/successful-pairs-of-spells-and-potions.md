# 2300. Successful Pairs of Spells and Potions

**Proved at 32 and 64 bits** · [Level 3 · Optimality and choices](learning-path.md#level-3) · [Problem](https://leetcode.com/problems/successful-pairs-of-spells-and-potions/)

A spell of 2 and potions `[2, 3, 4]` give two successes at threshold 6. Equality counts.

<!-- paired source -->

[C# solution](../../examples/algorithms/SuccessfulPairs/Solution.cs) · [C# proof](../../examples/algorithms/SuccessfulPairs/Proof.cs) · [F# solution](../../examples/algorithms/SuccessfulPairs/Solution.fs) · [F# proof](../../examples/algorithms/SuccessfulPairs/Proof.fs) · [Runtime tests](../../examples/algorithms/SuccessfulPairs/Program.cs)

## What the proof covers

- **Claim** (`EveryPair`): Every output slot counts qualifying potion occurrences for that spell, including ties at the target.
- **Inputs**: Each array has 1–100,000 entries. The observed spell is 1–100,000 and the target is 1–10¹⁰. Even negative potions are allowed.
- **How it checks**: The sort model tracks the rank of each occurrence. Products use 64-bit arithmetic. The arrays may coincide.
- **Keep in mind**: A positive spell is needed for qualifying potions to occupy a sorted suffix.

## How the proof works

Take spell 3, potions [2, 4, 1, 2] and target 6. In the sorted array [1, 2, 2, 4] the two original twos occupy positions 1 and 2. The last three positions qualify. Counting distinct values would miss a pair.

`EveryPair` calls the public method on the original arrays. Each length is between 1 and 100,000 and the target is between 1 and 10,000,000,000. Pick any spell index j and potion index k. Only the observed spell needs the problem's bound of 1 to 100,000. The proof allows every signed 32-bit potion value.

Before the call, the spec records [the sorted position](../reference/arrays-and-spans.md#tracking-an-occurrence-through-sorting) of potion k and computes whether its product reaches the target. After the call it checks the result length and the count at j. The original pair must qualify exactly when its position belongs to the last `count` slots. Each occurrence has its own slot, so this proves the count even when all or none qualify.

The verifier checks the copy, the output loop and the [binary search boundary](../topics/loops.md#checking-a-binary-search-boundary) using the framework sorting contract. It considers both distinct and shared input arrays. `SharedInputs` checks a small example with the same array [2, 1] in both roles and target 2. Returning [1, 2] would lose the spell order. `SuffixBoundary` and `IncreasingProducts` check the search and arithmetic separately.

## Check the example

[Set up DotNetProve](index.md#run-a-proof), then check both languages.

```sh
dotnet prove example SuccessfulPairs
```

## Try a mistake

Require the product to exceed the threshold. The potion of strength 3 stops qualifying.

The edit must refute `SharedInputs` in both languages at 32 and 64 bits.

```sh
dotnet prove example SuccessfulPairs --mistake
```

[Learning path](learning-path.md#level-3) · [Study plan](study-plan.md)
