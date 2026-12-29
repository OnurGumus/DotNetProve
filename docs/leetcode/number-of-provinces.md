# 547. Number of Provinces

**Proved at 32 and 64 bits** · [Level 4 · Structures and histories](learning-path.md#level-4) · [Problem](https://leetcode.com/problems/number-of-provinces/)

Two cities with just their own diagonal entries form two provinces. One road between them merges the groups.

[C# solution](../../examples/algorithms/Provinces/Solution.cs) · [C# proof](../../examples/algorithms/Provinces/Proof.cs) · [F# solution](../../examples/algorithms/Provinces/Solution.fs) · [F# proof](../../examples/algorithms/Provinces/Proof.fs) · [Runtime tests](../../examples/algorithms/Provinces/Program.cs)

- **Inputs** — A symmetric binary square matrix of side 1–200. The proof also allows zeroes on the diagonal.
- **Checked by** `CountComponents` — The result equals the number of connected components, including isolated cities.
- **Model** — The reference interprets a one as an undirected edge. Each vertex belongs to its own reachable set.
- **Limit** — An asymmetric matrix would require a different connectivity definition.
- **Mutation** — Follow zero entries instead of roads. Two disconnected cities appear connected.

<!-- paired source -->

## How the proof works

[`CountComponents`](../topics/prefix-sets-and-grids.md#searching-a-graph) checks the public result against the number of connected components of a symmetric binary adjacency matrix. It covers 1 to 200 cities, with either value on the diagonal.

Start a flood only at an unmarked city. The seed is marked before it is pushed. Every pop scans its complete matrix row. `FrontierEdge` checks the old and new marks and `FloodClosure` checks that every neighbor is included without crossing components. New cities are marked before insertion. Even a self-loop cannot schedule a duplicate. The stack empties after at most one pop per city.

On a path from the seed, a first unmarked vertex would have a marked predecessor whose row had already been scanned. Hence the flood covers its whole component. Symmetry makes these components disjoint. Before the outer scan reaches city *i*, exactly those components whose least city is smaller than *i* have been flooded. `ComponentMinimum` checks the resulting count update. Each component contributes once, at its minimum city.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `CountComponents` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py Provinces
python3 examples/algorithms/check.py --fsharp Provinces
python3 -B examples/algorithms/check-steps.py --only Provinces
```

[Learning path](learning-path.md#level-4) · [Study plan](study-plan.md)
