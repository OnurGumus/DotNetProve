# 162. Find Peak Element

**Proved at 32 and 64 bits** · [Level 1 · One result](learning-path.md#level-1) · [Problem](https://leetcode.com/problems/find-peak-element/)

In `[1, 3, 2]`, index 1 is higher than both neighbors. An endpoint needs to beat only its real neighbor.

<!-- paired source -->

[C# solution](../../examples/algorithms/FindPeak/Solution.cs) · [C# proof](../../examples/algorithms/FindPeak/Proof.cs) · [F# solution](../../examples/algorithms/FindPeak/Solution.fs) · [F# proof](../../examples/algorithms/FindPeak/Proof.fs) · [Runtime tests](../../examples/algorithms/FindPeak/Program.cs)

## What the proof covers

- **Claim** (`StrictPeak`): The returned index is in range and strictly higher than every existing neighbor.
- **Inputs**: 1–1,000 signed integers with unequal adjacent values.
- **How it checks**: Only real neighbors enter the comparison. A singleton qualifies even at the smallest integer.
- **Keep in mind**: Any strict peak is valid. The proof does not demand the global maximum.

## How the proof works

A rising edge guarantees a peak on the right, possibly at the last index. A falling edge gives the symmetric guarantee on the left. Adjacent values differ, so a flat edge never occurs. The tests try every pattern of rises and falls on fourteen positions.

**Checked by `StrictPeak`** — Compare only real neighbors. A singleton is a peak even at the minimum representable integer.

## Check the example

[Set up DotNetProve](index.md#run-a-proof), then check both languages.

```sh
dotnet prove example FindPeak
```

## Try a mistake

Reverse the slope comparison. On `[1, 2]` the search keeps the lower endpoint.

The edit must refute `StrictPeak` in both languages at 32 and 64 bits.

```sh
dotnet prove example FindPeak --mistake
```

[Learning path](learning-path.md#level-1) · [Study plan](study-plan.md)
