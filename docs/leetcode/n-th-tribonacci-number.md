# 1137. N-th Tribonacci Number

**Proved at 32 and 64 bits** · [Level 1 · One result](learning-path.md#level-1) · [Problem](https://leetcode.com/problems/n-th-tribonacci-number/)

Starting at 0, 1, 1, the next two terms are 2 and 4. Three previous entries determine each new term.

[C# solution](../../examples/algorithms/Tribonacci/Solution.cs) · [C# proof](../../examples/algorithms/Tribonacci/Proof.cs) · [F# solution](../../examples/algorithms/Tribonacci/Solution.fs) · [F# proof](../../examples/algorithms/Tribonacci/Proof.fs) · [Runtime tests](../../examples/algorithms/Tribonacci/Program.cs)

- **Inputs** — An index from zero through 37.
- **Checked by** `ThreeTerms` — The answer equals the entry of the sequence starting 0, 1, 1 with each later term the sum of the preceding three.
- **Model** — A separate 64-bit table provides the reference for the 32-bit return value.
- **Limit** — The next term exceeds the signed 32-bit result range.
- **Mutation** — Drop the final addend. The first computed term becomes 1.

<!-- paired source -->

## How the proof works

[Why a reference table works](proof-steps.md#reading-a-reference-table)

The sequence begins 0, 1, 1, 2, 4, 7. At step 5 the registers contain 1, 2, 4. The spec builds all 38 entries from the three seeds using 64-bit sums and compares the result at an arbitrary legal index. The tests independently build every entry through 37 and check the last value is 2,082,876,103.

**Checked by `ThreeTerms`** — The three starting values and the recurrence uniquely determine every legal answer.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `ThreeTerms` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py Tribonacci
python3 examples/algorithms/check.py --fsharp Tribonacci
python3 -B examples/algorithms/check-steps.py --only Tribonacci
```

[Learning path](learning-path.md#level-1) · [Study plan](study-plan.md)
