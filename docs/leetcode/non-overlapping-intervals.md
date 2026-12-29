# 435. Non-overlapping Intervals

**Proved at 32 and 64 bits** · [Level 3 · Optimality and choices](learning-path.md#level-3) · [Problem](https://leetcode.com/problems/non-overlapping-intervals/)

The intervals `[1, 2]` and `[2, 3]` touch at 2. Both can stay, so the removal count is zero.

[C# solution](../../examples/algorithms/EraseOverlap/Solution.cs) · [C# proof](../../examples/algorithms/EraseOverlap/Proof.cs) · [F# solution](../../examples/algorithms/EraseOverlap/Solution.fs) · [F# proof](../../examples/algorithms/EraseOverlap/Proof.fs) · [Runtime tests](../../examples/algorithms/EraseOverlap/Program.cs)

- **Inputs** — 1–100,000 endpoint pairs with start strictly below end. The proof accepts the full signed integer range.
- **Checked by** `FewestRemovals` — The answer is the minimum number of rows to remove so the rest are disjoint.
- **Model** — A packing and a covering of equal size certify optimality. Sorting must preserve whole rows, including duplicates.
- **Limit** — Touching endpoints are compatible because the intervals exclude their left endpoint.
- **Mutation** — Reject a start equal to the previous end. The algorithm removes one interval unnecessarily.

<!-- paired source -->

## How the proof works

After choosing [1, 2], the interval [2, 3] still fits. Replacing a chosen interval by a compatible one that finishes earlier leaves every later choice available. Tests enumerate all subsets on short inputs, including duplicates.

`FewestRemovals` calls the public method on 1 to 100,000 unsorted rows with `start < end`. Subtracting the result from the original length gives the number kept. The [packing and cover proof](../reference/arrays-and-spans.md#interval-packing-and-covering) interprets each row as (start, end]. At a shared endpoint only the earlier interval contains the point, so both can be kept.

The verifier checks the sort key and both column projections. It uses the framework guarantee that sorting permutes whole rows, including duplicates. For each prefix the scan has selected as many disjoint intervals as it has points covering the prefix. Any disjoint selection needs a different point for each member. The scan therefore keeps the maximum possible number. `EarlierFinish` also checks the local exchange rule.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `FewestRemovals` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py EraseOverlap
python3 examples/algorithms/check.py --fsharp EraseOverlap
python3 -B examples/algorithms/check-steps.py --only EraseOverlap
```

[Learning path](learning-path.md#level-3) · [Study plan](study-plan.md)
