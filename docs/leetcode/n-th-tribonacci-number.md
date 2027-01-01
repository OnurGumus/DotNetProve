# 1137. N-th Tribonacci Number

**Proved at 32 and 64 bits** · [Level 1 · One result](learning-path.md#level-1) · [Problem](https://leetcode.com/problems/n-th-tribonacci-number/)

Starting at 0, 1, 1, the next two terms are 2 and 4. Three previous entries determine each new term.

<!-- paired source -->

[C# solution](../../examples/algorithms/Tribonacci/Solution.cs) · [C# proof](../../examples/algorithms/Tribonacci/Proof.cs) · [F# solution](../../examples/algorithms/Tribonacci/Solution.fs) · [F# proof](../../examples/algorithms/Tribonacci/Proof.fs) · [Runtime tests](../../examples/algorithms/Tribonacci/Program.cs)

## What the proof covers

- **Claim** (`ThreeTerms`): The answer equals the entry of the sequence starting 0, 1, 1 with each later term the sum of the preceding three.
- **Inputs**: An index from zero through 37.
- **How it checks**: The three base cases and an equation relating four calls define the sequence.
- **Keep in mind**: The next term exceeds the signed 32-bit result range.

## How the proof works

Check the method at indices 0, 1 and 2. The answers must be 0, 1 and 1.
For any later index, compare the answer with the sum of the three earlier
answers in 64-bit arithmetic. A wrong sequence has a first wrong term.
It must break a base case or this equation, even though every call uses
the same method.

The runtime test counts ordered ways to write `n - 1` using 1, 2 and 3.
At `n = 4`, the possibilities are `1+1+1`, `1+2`, `2+1` and `3`.
Grouping by the final part explains the recurrence. The test counts
permutations with factorials and checks all 38 inputs, including zero separately.

**Checked by `ThreeTerms`** — The three starting values and the recurrence uniquely determine every legal answer.

## Check the example

[Set up DotNetProve](index.md#run-a-proof), then check both languages.

```sh
dotnet prove example Tribonacci
```

## Try a mistake

Drop the final addend. The first computed term becomes 1.

The edit must refute `ThreeTerms` in both languages at 32 and 64 bits.

```sh
dotnet prove example Tribonacci --mistake
```

[Learning path](learning-path.md#level-1) · [Study plan](study-plan.md)
