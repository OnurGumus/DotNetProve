# 2542. Maximum Subsequence Score

**Proved at 32 and 64 bits** · [Level 5 · Induction and strategy](learning-path.md#level-5) · [Problem](https://leetcode.com/problems/maximum-subsequence-score/)

With values `[3, 2]`, weights `[4, 5]` and k = 2, the sum is 5 and the minimum weight is 4. The score is 20.

[C# solution](../../examples/algorithms/MaxScore/Solution.cs) · [C# proof](../../examples/algorithms/MaxScore/Proof.cs) · [F# solution](../../examples/algorithms/MaxScore/Solution.fs) · [F# proof](../../examples/algorithms/MaxScore/Proof.fs) · [Runtime tests](../../examples/algorithms/MaxScore/Program.cs)

- **Inputs** — Two arrays of the same length 1–100,000, values 0–100,000, and a selection size k from one through that length.
- **Checked by** `BestSelection` — The result maximizes the sum from the first array times the minimum from the second over the same k distinct indices.
- **Model** — The proof trusts paired sorting, reversal, copying and priority order. Tied keys keep their paired values.
- **Limit** — Nonnegative sums and thresholds are essential to the comparison with every selection.
- **Mutation** — Add the threshold to the sum. The same selection scores 9.

<!-- paired source -->

## How the proof works

`BestSelection` calls the public method and compares its result with
`Prove.MaxOverSubsets` on the original arrays. The same *k* distinct
indices supply the sum of the first values and the minimum of the second
values. Both arrays have the same length from 1 to 100,000, every value
is between 0 and 100,000 inclusive, and *k* ranges from 1 to the length.

The proof uses the framework contracts for copying, paired sorting and
reversal. Each pair stays together, even for tied keys or aliased inputs.
In descending order of the second value, the last member of any selection
determines its minimum. At that position the heap holds the *k* largest
first values seen so far. Their sum is at least the chosen sum. Multiplying
by the nonnegative minimum shows that the scan covers every selection.

Conversely, take a prefix where the scan attained its best product.
The *k* largest first values in that prefix give a feasible selection.
Its minimum second value is at least the prefix threshold. Since the sum
is nonnegative, that selection scores at least the reported product.
Together the bounds prove equality. `PrefixScores` also checks the sweep
independently for any input order, including the running sum and overflow.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `ThresholdRecord`, `PrefixScores`, `BestSelection` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py MaxScore
python3 examples/algorithms/check.py --fsharp MaxScore
python3 -B examples/algorithms/check-steps.py --only MaxScore
```

[Learning path](learning-path.md#level-5) · [Study plan](study-plan.md)
