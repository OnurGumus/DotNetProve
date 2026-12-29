# 994. Rotting Oranges

**Proved at 32 and 64 bits** · [Level 4 · Structures and histories](learning-path.md#level-4) · [Problem](https://leetcode.com/problems/rotting-oranges/)

One rotten orange followed by two fresh ones in a row takes two minutes. Each minute advances the frontier by one cell.

[C# solution](../../examples/algorithms/RottingOranges/Solution.cs) · [C# proof](../../examples/algorithms/RottingOranges/Proof.cs) · [F# solution](../../examples/algorithms/RottingOranges/Solution.fs) · [F# proof](../../examples/algorithms/RottingOranges/Proof.fs) · [Runtime tests](../../examples/algorithms/RottingOranges/Program.cs)

- **Inputs** — A rectangular grid with 1–10 rows and 1–10 columns. Empty, fresh and rotten cells use 0, 1 and 2. Rows must be distinct arrays.
- **Checked by** `MaximumDistance` — The result is the last infection time, zero with no fresh fruit, or −1 for any unreachable fresh cell.
- **Model** — The reference starts at every rotten cell simultaneously. Each minute crosses one shared side.
- **Limit** — The in-place updates require independent rows. Two indices referring to the same row violate that assumption.
- **Mutation** — Add two minutes per layer. A single adjacent orange then takes two minutes.

<!-- paired source -->

## How the proof works

[`MaximumDistance`](../topics/prefix-sets-and-grids.md#shortest-distances-on-a-grid) checks the public return value on nonempty rectangular grids up to 10 by 10. The rows must be distinct arrays so that changing a cell changes only that position. The reference takes its snapshot before the solution changes the grid. It returns −1 for any unreachable fresh cell and zero for an empty set of fresh cells.

The initial scan counts each fresh cell and enqueues every rotten cell once at time zero. A wave can cross exactly one horizontal or vertical edge per minute. Each pop tries those four neighbors after bounds checks. `InfectOnce` checks the fresh-to-rotten transition, preservation of other positions and rejection of a second attempt. Immediate marking prevents two simultaneous sources from scheduling the same fruit.

The queue initially has only time zero. With head time *t*, every later entry has time *t* or *t* + 1. `EarliestMinute` checks the new tail at *t* + 1. No pending parent could offer an earlier time, and any parent from an earlier minute already tried this neighbor. Induction on the waves gives the earliest infection time for each reached cell. At most 100 cells enter the queue.

`RemainingFruit` checks conservation of the initial count and the final decision. Successful times never decrease, so assigning the last one keeps their maximum, initially zero. At exhaustion every path from an initial source through fresh cells has been explored. Otherwise the first unreached cell on that path would have been infected by its predecessor. A positive remaining count means completion is impossible. With none left, the maximum time is both necessary and sufficient.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `MaximumDistance` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py RottingOranges
python3 examples/algorithms/check.py --fsharp RottingOranges
python3 -B examples/algorithms/check-steps.py --only RottingOranges
```

[Learning path](learning-path.md#level-4) · [Study plan](study-plan.md)
