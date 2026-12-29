# 338. Counting Bits

**Proved at 32 and 64 bits** · [Level 1 · One result](learning-path.md#level-1) · [Problem](https://leetcode.com/problems/counting-bits/)

The binary digits of 5 are 101. Removing the low bit leaves 10, which has one set bit. The removed bit adds one.

[C# solution](../../examples/algorithms/CountingBits/Solution.cs) · [C# proof](../../examples/algorithms/CountingBits/Proof.cs) · [F# solution](../../examples/algorithms/CountingBits/Solution.fs) · [F# proof](../../examples/algorithms/CountingBits/Proof.fs) · [Runtime tests](../../examples/algorithms/CountingBits/Program.cs)

- **Inputs** — An upper bound from zero through 100,000.
- **Checked by** `EveryBitCount` — The returned array gives the number of set bits at every index from zero through the bound.
- **Model** — Zero has count zero. Each positive index contributes its low bit plus the count at half the index rounded down.
- **Limit** — The recurrence covers nonnegative indices only.
- **Mutation** — Mask away the low bit. The count for 1 becomes zero.

<!-- paired source -->

## How the proof works

For 13, binary 1101, the answer is the count for 6 plus one. Division by two always points to a smaller completed entry. The proof relates shifts and masks to integer quotient and remainder. A runtime check compares all entries through 100,000 with `BitOperations.PopCount`.

**Checked by `EveryBitCount`** — The zero entry and the quotient and remainder rule uniquely determine the population count of every entry.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `EveryBitCount` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py CountingBits
python3 examples/algorithms/check.py --fsharp CountingBits
python3 -B examples/algorithms/check-steps.py --only CountingBits
```

[Learning path](learning-path.md#level-1) · [Study plan](study-plan.md)
