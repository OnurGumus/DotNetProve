# 1466. Reorder Routes to Make All Paths Lead to the City Zero

**Proved at 32 and 64 bits** · [Level 4 · Structures and histories](learning-path.md#level-4) · [Problem](https://leetcode.com/problems/reorder-routes-to-make-all-paths-lead-to-the-city-zero/)

A single road from 0 to 1 points away from the capital. Exactly one reversal is necessary.

<!-- paired source -->

[C# solution](../../examples/algorithms/ReorderRoutes/Solution.cs) · [C# proof](../../examples/algorithms/ReorderRoutes/Proof.cs) · [F# solution](../../examples/algorithms/ReorderRoutes/Solution.fs) · [F# proof](../../examples/algorithms/ReorderRoutes/Proof.fs) · [Runtime tests](../../examples/algorithms/ReorderRoutes/Program.cs)

## What the proof covers

- **Claim** (`CountOutwardEdges`): The result counts exactly the roads pointing away from zero, the minimum number to reverse.
- **Inputs**: 1–50,000 cities with one directed road per edge of a connected undirected tree rooted at zero.
- **How it checks**: Every non-root city has one parent. Removing a road separates its entire subtree from zero.
- **Keep in mind**: Cycles or alternative routes can make a reversal unnecessary and fall outside the tree assumption.

## How the proof works

[`CountOutwardEdges`](../topics/prefix-sets-and-grids.md#counting-edges-in-a-rooted-tree) checks the public result against the number of roads whose destination has the source as its parent. The proof covers trees of up to 50,000 cities, in any edge order, assuming ordinary collection behavior and successful allocation.

Both adjacency entries for a road store the same original source. Root the undirected tree at city zero. When a city is popped with its parent, each other neighbor lies in a different child subtree. Otherwise the edges back to the root would form a cycle. The root's parent sentinel cannot equal a city. Induction on depth now gives exactly one push per city, with its unique parent. Connectivity ensures no city is omitted.

`EdgeAccounting` checks the two scans of one road. The parent scan charges its forced cost and the return scan adds nothing. `ForcedDirection` checks that a charge of one means the source must switch to the child. Cutting the road separates the child subtree from zero, so every feasible solution needs that direction. Orienting all edges accordingly lets every city follow parent links to zero. The total is therefore achievable and necessary, with at most 49,999 charges.

## Check the example

[Set up DotNetProve](index.md#run-a-proof), then check both languages.

```sh
dotnet prove example ReorderRoutes
```

## Try a mistake

Charge again on the edge back to the parent. The same road counts twice.

The edit must refute `CountOutwardEdges` in both languages at 32 and 64 bits.

```sh
dotnet prove example ReorderRoutes --mistake
```

[Learning path](learning-path.md#level-4) · [Study plan](study-plan.md)
