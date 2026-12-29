# 739. Daily Temperatures

**Proved at 32 and 64 bits** · [Level 2 · Every position](learning-path.md#level-2) · [Problem](https://leetcode.com/problems/daily-temperatures/)

For temperatures `[70, 70, 71]` the waits are `[2, 1, 0]`. An equal day provides no relief.

[C# solution](../../examples/algorithms/DailyTemperatures/Solution.cs) · [C# proof](../../examples/algorithms/DailyTemperatures/Proof.cs) · [F# solution](../../examples/algorithms/DailyTemperatures/Solution.fs) · [F# proof](../../examples/algorithms/DailyTemperatures/Proof.fs) · [Runtime tests](../../examples/algorithms/DailyTemperatures/Program.cs)

- **Inputs** — 1–100,000 daily temperatures. The proof allows signed integers beyond 30–100.
- **Checked by** `FirstWarmer` — Each slot gives the wait until the first strictly warmer day or zero if no warmer day follows.
- **Model** — A comparison with every intervening position rules out an earlier qualifying day.
- **Limit** — Equal temperatures must be skipped even when they repeat through the final day.
- **Mutation** — Keep an equal temperature as a valid answer. The first day then waits only one day.

<!-- paired source -->

## How the proof works

For [70, 69, 69, 72], a jump from either 69 lands on 72. If today is at least as warm as a later day, every position its jump bypasses is also too cold for today. The invariant follows one arbitrary challenger through the entire backwards scan. A zero answer must rule out every later day.

The solution receives only the temperature array. The spec picks an arbitrary day `k`. For example, when day 0 jumps from day 1 to day 3, choosing `k = 2` asks whether the skipped day could have been warmer. The verifier checks this for every jump, including a jump to the end when the later day has no warmer successor.

**Checked by `FirstWarmer`** — The output length matches the input. Each positive wait reaches a warmer day without passing an earlier warmer one. Each zero excludes all warmer successors.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `FirstWarmer` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py DailyTemperatures
python3 examples/algorithms/check.py --fsharp DailyTemperatures
python3 -B examples/algorithms/check-steps.py --only DailyTemperatures
```

[Learning path](learning-path.md#level-2) · [Study plan](study-plan.md)
