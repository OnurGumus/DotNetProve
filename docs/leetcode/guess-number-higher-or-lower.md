# 374. Guess Number Higher or Lower

**Proved at 32 and 64 bits** · [Level 1 · One result](learning-path.md#level-1) · [Problem](https://leetcode.com/problems/guess-number-higher-or-lower/)

With upper bound 3 and hidden number 2, the first midpoint is already the answer.

<!-- paired source -->

[C# solution](../../examples/algorithms/GuessNumber/Solution.cs) · [C# proof](../../examples/algorithms/GuessNumber/Proof.cs) · [F# solution](../../examples/algorithms/GuessNumber/Solution.fs) · [F# proof](../../examples/algorithms/GuessNumber/Proof.fs) · [Runtime tests](../../examples/algorithms/GuessNumber/Program.cs)

## What the proof covers

- **Claim** (`FindsHiddenNumber`): The search returns the hidden integer for every legal pair of bounds and pick.
- **Inputs**: Any hidden integer from one through the upper bound, which can reach 2,147,483,647.
- **How it checks**: A local judge compares each guess with the same fixed pick.
- **Keep in mind**: The external judge must use the same feedback convention and keep its pick fixed.

## How the proof works

For a hidden 6 in 1 through 10, a guess of 5 rules out 1 through 5. A guess of 8 then keeps 6 through 8. The midpoint uses the distance between the bounds so their sum cannot overflow. The local `Pick` and `guess` members simulate the judge. The verifier checks that the hidden number stays between the two bounds and their distance decreases on every iteration. On LeetCode, inherit the provided game class and use its feedback method.

**Checked by `FindsHiddenNumber`** — Every legal hidden number is found, even when the upper bound is Int32.MaxValue.

## Check the example

[Set up DotNetProve](index.md#run-a-proof), then check both languages.

```sh
dotnet prove example GuessNumber
```

## Try a mistake

Treat equality like a guess that is too small. The update discards the hidden number.

The runtime exercise checks both languages. The original must return `2` and the edited copy must return `3`.

```sh
dotnet prove example GuessNumber --mistake
```

[Learning path](learning-path.md#level-1) · [Study plan](study-plan.md)
