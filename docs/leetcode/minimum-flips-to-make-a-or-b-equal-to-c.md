# 1318. Minimum Flips to Make a OR b Equal to c

**Proved at 32 and 64 bits** · [Level 2 · Every position](learning-path.md#level-2) · [Problem](https://leetcode.com/problems/minimum-flips-to-make-a-or-b-equal-to-c/)

At one bit position, both inputs are 1 and the target is 0. Both inputs must flip.

<!-- paired source -->

[C# solution](../../examples/algorithms/MinimumFlips/Solution.cs) · [C# proof](../../examples/algorithms/MinimumFlips/Proof.cs) · [F# solution](../../examples/algorithms/MinimumFlips/Solution.fs) · [F# proof](../../examples/algorithms/MinimumFlips/Proof.fs) · [Runtime tests](../../examples/algorithms/MinimumFlips/Program.cs)

## What the proof covers

- **Claim** (`AllColumns`): The method returns the minimum number of flips in the two operands needed to obtain the target OR.
- **Inputs**: Three integers from 1 through 1,000,000,000.
- **How it checks**: Each of the 30 relevant columns has an attainable minimum. Costs add because a flip changes one bit.
- **Keep in mind**: The target stays fixed. Higher and sign bits are zero within the stated range.

## How the proof works

For input bits 1 and 1 with target 0, both ones must clear. Counting mismatching columns alone misses one flip. A second mask counts these double repairs. The proof constructs an attainable minimum for a single column, then compares the running total with the two masks for all thirty possible columns.

**Checked by `CheapestRepair` and `AllColumns`** — The per-column minimum is attainable and the total agrees with the mismatch count plus the second flips.

## Check the example

[Set up DotNetProve](index.md#run-a-proof), then check both languages.

```sh
dotnet prove example MinimumFlips
```

## Try a mistake

Count just the first input when the target bit is zero. The second flip disappears.

The edit must refute `CheapestRepair` in both languages at 32 and 64 bits.

```sh
dotnet prove example MinimumFlips --mistake
```

[Learning path](learning-path.md#level-2) · [Study plan](study-plan.md)
