# 452. Minimum Number of Arrows to Burst Balloons

**Proved at 32 and 64 bits** · [Level 3 · Optimality and choices](learning-path.md#level-3) · [Problem](https://leetcode.com/problems/minimum-number-of-arrows-to-burst-balloons/)

The closed balloons `[1, 2]` and `[2, 3]` share the point 2. One arrow hits both.

[C# solution](../../examples/algorithms/MinimumArrows/Solution.cs) · [C# proof](../../examples/algorithms/MinimumArrows/Proof.cs) · [F# solution](../../examples/algorithms/MinimumArrows/Solution.fs) · [F# proof](../../examples/algorithms/MinimumArrows/Proof.fs) · [Runtime tests](../../examples/algorithms/MinimumArrows/Program.cs)

- **Inputs** — 1–100,000 pairs of signed 32-bit endpoints with start strictly below end.
- **Checked by** `MinimumShots` — The result is the minimum number of points hitting every closed interval.
- **Model** — The proof pairs a covering with equally many disjoint intervals and trusts sorting to preserve each row.
- **Limit** — Both endpoints belong to a balloon. A single arrow can hit two balloons that just touch.
- **Mutation** — Fire again when a balloon starts exactly at the previous arrow. Touching intervals then cost a second arrow.

<!-- paired source -->

## How the proof works

The closed intervals [1, 2] and [2, 3] share a shot at 2. Move a shot hitting the earliest ending balloon to that endpoint. Any balloon it already hit starts no later than the old position and ends no earlier than the chosen endpoint. Tests try all subsets of right endpoints.

`MinimumShots` calls the public method on 1 to 100,000 unsorted rows with `start < end`. The [same certificate](../reference/arrays-and-spans.md#interval-packing-and-covering) now uses closed intervals. A balloon that starts exactly at the previous shot is already hit.

The verifier checks that sorting uses the right endpoint and both projected columns follow that same order. It relies on the framework sort preserving every row. A new shot adds a balloon disjoint from all previously selected balloons. Every balloon contains a shot, and no shot can hit two of the selected balloons. The reported count is therefore minimal. `RightmostShot` also checks the local exchange rule.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `MinimumShots` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py MinimumArrows
python3 examples/algorithms/check.py --fsharp MinimumArrows
python3 -B examples/algorithms/check-steps.py --only MinimumArrows
```

[Learning path](learning-path.md#level-3) · [Study plan](study-plan.md)
