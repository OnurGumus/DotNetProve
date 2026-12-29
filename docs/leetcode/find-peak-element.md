# 162. Find Peak Element

**Proved at 32 and 64 bits** · [Level 1 · One result](learning-path.md#level-1) · [Problem](https://leetcode.com/problems/find-peak-element/)

In `[1, 3, 2]`, index 1 is higher than both neighbors. An endpoint needs to beat only its real neighbor.

[C# solution](../../examples/algorithms/FindPeak/Solution.cs) · [C# proof](../../examples/algorithms/FindPeak/Proof.cs) · [F# solution](../../examples/algorithms/FindPeak/Solution.fs) · [F# proof](../../examples/algorithms/FindPeak/Proof.fs) · [Runtime tests](../../examples/algorithms/FindPeak/Program.cs)

- **Inputs** — 1–1,000 signed integers with unequal adjacent values.
- **Checked by** `StrictPeak` — The returned index is in range and strictly higher than every existing neighbor.
- **Model** — Only real neighbors enter the comparison. A singleton qualifies even at the smallest integer.
- **Limit** — Any strict peak is valid. The proof does not demand the global maximum.
- **Mutation** — Reverse the slope comparison. On `[1, 2]` the search keeps the lower endpoint.

<!-- paired source -->

## How the proof works

A rising edge guarantees a peak on the right, possibly at the last index. A falling edge gives the symmetric guarantee on the left. Adjacent values differ, so a flat edge never occurs. The tests try every pattern of rises and falls on fourteen positions.

**Checked by `StrictPeak`** — Compare only real neighbors. A singleton is a peak even at the minimum representable integer.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `StrictPeak` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py FindPeak
python3 examples/algorithms/check.py --fsharp FindPeak
python3 -B examples/algorithms/check-steps.py --only FindPeak
```

[Learning path](learning-path.md#level-1) · [Study plan](study-plan.md)
