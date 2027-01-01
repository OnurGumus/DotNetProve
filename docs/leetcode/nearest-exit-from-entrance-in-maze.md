# 1926. Nearest Exit from Entrance in Maze

**Proved at 32 and 64 bits** · [Level 4 · Structures and histories](learning-path.md#level-4) · [Problem](https://leetcode.com/problems/nearest-exit-from-entrance-in-maze/)

Start at the middle of a three-by-three maze. If the only open neighbor is the right boundary, the nearest exit is one move away.

<!-- paired source -->

[C# solution](../../examples/algorithms/NearestExit/Solution.cs) · [C# proof](../../examples/algorithms/NearestExit/Proof.cs) · [F# solution](../../examples/algorithms/NearestExit/Solution.fs) · [F# proof](../../examples/algorithms/NearestExit/Proof.fs) · [Runtime tests](../../examples/algorithms/NearestExit/Program.cs)

## What the proof covers

- **Claim** (`MinimumDistance`): The return value is the shortest distance to another open boundary cell, or −1 if none is reachable.
- **Inputs**: A rectangular maze with 1–100 rows and 1–100 columns with an open entrance. Only dots are traversable.
- **How it checks**: Each horizontal or vertical move costs one. The distance reference excludes the entrance even on the boundary.
- **Keep in mind**: Diagonal moves and walls with a traversal cost are outside the model.

## How the proof works

[`MinimumDistance`](../topics/prefix-sets-and-grids.md#shortest-distances-on-a-grid) checks the public method on every nonempty rectangular maze up to 100 by 100 with an open entrance. It compares the result with the least positive distance to a boundary position, using −1 if none qualifies.

Start at the open entrance with distance zero. For each removed cell try exactly the four cells obtained by adding or subtracting one from one coordinate. The row check precedes indexing. `OpenOnce` checks the column bounds, wall test, and the mark update at an arbitrary position. Each row owns a separate mark array. Only a new open cell is enqueued, and each entry has a concrete path by extending its parent's path.

At a pop of distance *d*, the remaining FIFO entries have distance *d* or *d* + 1 in that order. `ShortestLayer` checks that appending *d* + 1 preserves the order and beats or ties any other still-pending predecessor. A shorter route would have reached a predecessor in an earlier layer. Induction from the entrance shows the recorded distances are shortest. A simple path has at most 9,999 moves.

`BoundaryAfterMove` excludes the entrance and recognizes each other border cell. The first accepted pop is consequently a nearest exit. If the queue empties, a first unseen cell on any open path would have been discovered by its predecessor, so no reachable exit remains.

## Check the example

[Set up DotNetProve](index.md#run-a-proof), then check both languages.

```sh
dotnet prove example NearestExit
```

## Try a mistake

Visit the left neighbor twice. The only exit to the right is missed.

The edit must refute `MinimumDistance` in both languages at 32 and 64 bits.

```sh
dotnet prove example NearestExit --mistake
```

[Learning path](learning-path.md#level-4) · [Study plan](study-plan.md)
