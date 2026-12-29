# 374. Guess Number Higher or Lower

**Proved at 32 and 64 bits** · [Level 1 · One result](learning-path.md#level-1) · [Problem](https://leetcode.com/problems/guess-number-higher-or-lower/)

With upper bound 3 and hidden number 2, the first midpoint is already the answer.

[C# solution](../../examples/algorithms/GuessNumber/Solution.cs) · [C# proof](../../examples/algorithms/GuessNumber/Proof.cs) · [F# solution](../../examples/algorithms/GuessNumber/Solution.fs) · [F# proof](../../examples/algorithms/GuessNumber/Proof.fs) · [Runtime tests](../../examples/algorithms/GuessNumber/Program.cs)

- **Inputs** — Any hidden integer from one through the upper bound, which can reach 2,147,483,647.
- **Checked by** `FindsHiddenNumber` — The search returns the hidden integer for every legal pair of bounds and pick.
- **Model** — A local judge compares each guess with the same fixed pick.
- **Limit** — The external judge must use the same feedback convention and keep its pick fixed.
- **Mutation** — Treat equality like a guess that is too small. The update discards the hidden number.

<!-- paired source -->

## How the proof works

For a hidden 6 in 1 through 10, a guess of 5 rules out 1 through 5. A guess of 8 then keeps 6 through 8. The midpoint uses the distance between the bounds so their sum cannot overflow. The local `Pick` and `guess` members simulate the judge. The verifier checks that the hidden number stays between the two bounds and their distance decreases on every iteration. On LeetCode, inherit the provided game class and use its feedback method.

**Checked by `FindsHiddenNumber`** — Every legal hidden number is found, even when the upper bound is Int32.MaxValue.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The runtime exercise checks both languages. The original must return `2` and the edited copy must return `3`.

```sh
python3 examples/algorithms/check.py GuessNumber
python3 examples/algorithms/check.py --fsharp GuessNumber
python3 -B examples/algorithms/check-steps.py --only GuessNumber
```

[Learning path](learning-path.md#level-1) · [Study plan](study-plan.md)
