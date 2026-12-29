# 136. Single Number

**Proved at 32 and 64 bits** · [Level 1 · One result](learning-path.md#level-1) · [Problem](https://leetcode.com/problems/single-number/)

In `[2, 2, 1]`, the two copies of 2 cancel and 1 remains.

[C# solution](../../examples/algorithms/SingleNumber/Solution.cs) · [C# proof](../../examples/algorithms/SingleNumber/Proof.cs) · [F# solution](../../examples/algorithms/SingleNumber/Solution.fs) · [F# proof](../../examples/algorithms/SingleNumber/Proof.fs) · [Runtime tests](../../examples/algorithms/SingleNumber/Program.cs)

- **Inputs** — 1–30,000 signed integers. The problem requires pairs except for one singleton. The bit claim accepts arbitrary multiplicities.
- **Checked by** `OddMultiplicityBit` — Each result bit equals the parity of the number of inputs carrying that bit.
- **Model** — The prefix mask starts empty and cancels equal bits in pairs.
- **Limit** — Identifying a unique element requires the multiplicity rule. Multiple odd counts can produce a value absent from the array.
- **Mutation** — Combine bits with OR. The bit from the repeated 2 survives and the result is 3.

<!-- paired source -->

## How the proof works

The proof packs all 32 parities into one integer per prefix. The first mask is zero. Each new mask keeps the bits set in exactly one of the previous mask and the next number. This determines a unique table for every input, including negative numbers. Each bit, including bit 31, toggles whenever it appears. Two occurrences cancel even when far apart, so only the unpaired number contributes to the final parity. The specification requires that stronger per-bit rule for arbitrary arrays without assuming a particular arrangement of the pairs.

**Checked by `OddMultiplicityBit`** — Each bit of the returned integer equals the parity of that input bit. On the promised inputs this identifies the unique value.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `OddMultiplicityBit` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py SingleNumber
python3 examples/algorithms/check.py --fsharp SingleNumber
python3 -B examples/algorithms/check-steps.py --only SingleNumber
```

[Learning path](learning-path.md#level-1) · [Study plan](study-plan.md)
