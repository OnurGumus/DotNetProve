# 2130. Maximum Twin Sum of a Linked List

**Proved at 32 and 64 bits** · [Level 4 · Structures and histories](learning-path.md#level-4) · [Problem](https://leetcode.com/problems/maximum-twin-sum-of-a-linked-list/)

For `[5, 4, 2, 1]`, both pairs total 6. Each node pairs with its mirror position.

<!-- paired source -->

[C# solution](../../examples/algorithms/PairSum/Solution.cs) · [C# proof](../../examples/algorithms/PairSum/Proof.cs) · [F# solution](../../examples/algorithms/PairSum/Solution.fs) · [F# proof](../../examples/algorithms/PairSum/Proof.fs) · [Runtime tests](../../examples/algorithms/PairSum/Program.cs)

## What the proof covers

- **Claim** (`TwinMaximum`): The result bounds every twin sum and at least one pair attains it.
- **Inputs**: Lists of 2–100,000 values in 1–100,000. The proof also accepts odd lengths.
- **How it checks**: The proof builds a chain from its values and pairs positions equally far from the ends.
- **Keep in mind**: For an odd length the center is unpaired. The result claim does not require preserving the links.

## How the proof works

For `5 → 4 → 2 → 3`, the outer pair sums to 8 and the inner pair sums to 6.
Returning 9 would bound both sums, but no pair reaches 9. Returning 6 would
pick a real pair, but miss the larger sum.

**Checked by `TwinMaximum`** — The spec builds a chain from the input values
and calls `PairSum`. Every allowed list has such a sequence, including lists
with repeated values. The verifier [checks the copy](../topics/linked-lists.md#copying-values-in-order)
and follows the call to `Maximum`. Each completed entry holds the sum at
indices `i` and `n - 1 - i`. The result bounds every sum and equals at least
one of them. The proof covers lengths 2 through 100,000 and values 1 through
100,000. It also works for odd lengths, leaving the middle node unpaired.

## Check the example

[Set up DotNetProve](index.md#run-a-proof), then check both languages.

```sh
dotnet prove example PairSum
```

## Try a mistake

Subtract the mirror value. Two nodes holding 5 and 1 yield 4 instead of 6.

The edit must refute `TwinMaximum` in both languages at 32 and 64 bits.

```sh
dotnet prove example PairSum --mistake
```

[Learning path](learning-path.md#level-4) · [Study plan](study-plan.md)
