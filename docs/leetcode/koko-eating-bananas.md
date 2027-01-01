# 875. Koko Eating Bananas

**Proved at 32 and 64 bits** · [Level 3 · Optimality and choices](learning-path.md#level-3) · [Problem](https://leetcode.com/problems/koko-eating-bananas/)

For one pile of 6 and two hours, speed 3 finishes exactly on time. Speed 2 needs a third hour.

<!-- paired source -->

[C# solution](../../examples/algorithms/EatingSpeed/Solution.cs) · [C# proof](../../examples/algorithms/EatingSpeed/Proof.cs) · [F# solution](../../examples/algorithms/EatingSpeed/Solution.fs) · [F# proof](../../examples/algorithms/EatingSpeed/Proof.fs) · [Runtime tests](../../examples/algorithms/EatingSpeed/Program.cs)

## What the proof covers

- **Claim** (`FirstFeasibleRate`): The returned speed meets the deadline and every slower positive speed misses it.
- **Inputs**: 1–10,000 piles of 1–10⁹ bananas. The deadline ranges from the pile count to 10⁹ hours.
- **How it checks**: A reference table adds rounded-up hours for any candidate speed. One hour can serve only one pile.
- **Keep in mind**: The lower bound on the deadline guarantees a feasible speed.

## How the proof works

A pile of 7 at speed 3 takes three hours. Reserve the first banana, divide the remaining 6 by 3, then add one hour. Even an exact multiple works because reserving that banana removes the extra hour. A long accumulator handles the slowest speed across 10,000 large piles.

`WholeHours` checks rounding for one pile. `DeadlineBoundary` covers totals up to ten trillion hours and includes equality. `FirstFeasibleRate` compares the public result with an arbitrary legal rate. A proof-only array records the cumulative hours at that rate, starting at zero. It exists for every input because each of at most 10,000 piles costs at most a billion hours.

For each prefix of piles, a faster midpoint takes at most the reference time and a slower one takes at least that time. The outer search keeps every feasible candidate at or above the lower bound and every infeasible candidate below the upper bound. A loop in the spec checks that at a billion bananas per hour the first `j` piles take exactly `j` hours. The deadline allows at least that many hours for all the piles. This proves feasibility at the upper endpoint as well. When the bounds meet, the returned speed is at most a candidate exactly when the candidate meets the deadline. See [how the two sums are compared](../topics/loops.md#searching-with-a-running-total).

## Check the example

[Set up DotNetProve](index.md#run-a-proof), then check both languages.

```sh
dotnet prove example EatingSpeed
```

## Try a mistake

Reject equality at the deadline. Speed 3 is incorrectly discarded.

The edit must refute `DeadlineBoundary` in both languages at 32 and 64 bits.

```sh
dotnet prove example EatingSpeed --mistake
```

[Learning path](learning-path.md#level-3) · [Study plan](study-plan.md)
