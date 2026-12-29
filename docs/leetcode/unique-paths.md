# 62. Unique Paths

**Proved at 32 and 64 bits** · [Level 2 · Every position](learning-path.md#level-2) · [Problem](https://leetcode.com/problems/unique-paths/)

On a two-by-three grid the single downward move can happen in any of three positions. There are three paths.

[C# solution](../../examples/algorithms/UniquePaths/Solution.cs) · [C# proof](../../examples/algorithms/UniquePaths/Proof.cs) · [F# solution](../../examples/algorithms/UniquePaths/Solution.fs) · [F# proof](../../examples/algorithms/UniquePaths/Proof.fs) · [Runtime tests](../../examples/algorithms/UniquePaths/Program.cs)

- **Inputs** — Both dimensions are 1–100 and the problem guarantees at most 2,000,000,000 paths.
- **Checked by** `GridPaths` — The result equals the destination entry in the table of rightward and downward path counts.
- **Model** — The first row and column contain ones. Every other cell sums its two predecessors. Every partial route extends to the destination.
- **Limit** — Dimensions alone do not suffice. A grid whose path count exceeds signed 32-bit range has no admissible reference table.
- **Mutation** — Seed the first row with zeroes. No count can grow from that base.

<!-- paired source -->

## How the proof works

On a 3 by 3 board, the rows evolve from [1, 1, 1] to [1, 2, 3] to [1, 3, 6]. Before writing column j, the entry to the left is current and the entry at j still belongs to the row above. The tests count choices of down moves with arbitrary-precision arithmetic for every legal pair of dimensions.

`GridPaths` checks the public method for dimensions 1 through 100. The reference table has ones along both edges. Every other entry is the sum from above and from the left, checked in 64-bit arithmetic. Each row starts 128 entries after the preceding row, so the low seven bits select a column. Padding between rows has no constraints.

The table exists for every permitted answer. Any route to an intermediate cell extends to a distinct route to the destination by a fixed suffix, so no intermediate count exceeds the final count. The [rolling row walkthrough](../topics/loops.md#reusing-one-row-in-nested-loops) shows how the verifier connects the buffer to two consecutive rows of the specification.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `GridPaths` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py UniquePaths
python3 examples/algorithms/check.py --fsharp UniquePaths
python3 -B examples/algorithms/check-steps.py --only UniquePaths
```

[Learning path](learning-path.md#level-2) · [Study plan](study-plan.md)
