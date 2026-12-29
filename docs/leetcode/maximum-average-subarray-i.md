# 643. Maximum Average Subarray I

**Proved at 32 and 64 bits** · [Level 2 · Every position](learning-path.md#level-2) · Sliding window · [Problem](https://leetcode.com/problems/maximum-average-subarray-i/)

For `[1, 12, -5, -6, 50, 3]` and `k = 4`, the three window sums are 2,
51 and 42. They all have the same denominator. We can pick 51 using
integer comparisons and divide just once to get 12.75.

[C# solution](../../examples/algorithms/MaxAverage/Solution.cs) · [C# proof](../../examples/algorithms/MaxAverage/Proof.cs) · [F# solution](../../examples/algorithms/MaxAverage/Solution.fs) · [F# proof](../../examples/algorithms/MaxAverage/Proof.fs) · [Runtime tests](../../examples/algorithms/MaxAverage/Program.cs)

- **Inputs** — 1–100,000 integers in −10,000…10,000 and a width from one through the length.
- **Checked by** `BestMean` — The result equals the greatest full-window sum divided by the width as a double.
- **Model** — The reference ranges over contiguous windows and uses binary64 division after the exact integer sum.
- **Limit** — The result can round when the rational mean has no exact binary representation.
- **Mutation** — Divide the best sum by one extra position. The divisor must equal the window width.

<!-- paired source -->

## Describe the answer independently

The same two-argument solution runs in both builds. In the proof,
`Windows` chooses every contiguous block of exactly `k` entries.
`Sum` scores each block and `Max` selects the largest score.

```csharp
var windows = Prove.Windows(nums, k);
var sums = Prove.Sum(windows);
int best = Prove.Max(sums);
return new Solution().FindMaxAverage(nums, k) == (double)best / k;
```

The [window scores](../topics/loops.md#summing-integer-windows) describe
the result without making the solution store a table or remember the
index of a winner. The [vowel example](maximum-number-of-vowels-in-a-substring-of-given-length.md)
uses the same selection and reduction with a different scoring rule.

## Follow the moving boundary

Before iteration `i`, the running sum covers the last `k` entries of
the processed prefix, or the entire prefix if it is shorter. The next
entry arrives at index `i`. If the window was full, the entry at
`i - k` leaves.

| Full window | Arriving | Departing | Sum | Best so far |
| --- | ---: | ---: | ---: | ---: |
| `[1, 12, -5, -6]` | −6 | None | 2 | 2 |
| `[12, -5, -6, 50]` | 50 | 1 | 51 | 51 |
| `[-5, -6, 50, 3]` | 3 | 12 | 42 | 51 |

## Prove that the winner is real

Before the first full window, the best score is `int.MinValue`.
The first full sum replaces it. Every later step keeps a previous
winner or selects the newly completed window. Either choice gives an
attainable score at least as large as every sum seen so far. The prover
checks the initial state and the actual loop update against this rule
for an arbitrary iteration.

Every candidate has the same positive denominator. The cast happens
before division so the winning mean keeps its fractional part. The
[quotient check](prover-gaps.md#comparing-averages) verifies the returned
`double`, including rounding. At magnitudes up to 10,000, one step between
adjacent doubles is at most 2⁻³⁹, within the problem's 10⁻⁵ tolerance.

## Why the accumulator fits

Each window contains at most 100,000 entries with magnitude at most
10,000. Its sum has magnitude at most 1,000,000,000. The expression
`nums[i] - outgoing` has magnitude at most 20,000. Even adding these
two bounds gives only 1,000,020,000, safely within `int`. The proof
checks the intermediate arithmetic as well as the final sum.

The scan takes linear time and constant extra space.

## Reproduce the result

Use the [repository setup](index.md#run-a-proof).

```sh
python3 examples/algorithms/check.py MaxAverage
python3 examples/algorithms/check.py --fsharp MaxAverage
```

```text
112309 tests passed.
MaxAverage proved at 32, 64 bits — BestMean
```

The proof covers every legal width from 1 through the input length, up
to 100,000 entries in the range −10,000 through 10,000. The tests sum
each candidate directly for every width and every array of lengths 1
through 6 over −2 through 2. Four further tests include both extreme sums.

## Try a mistake

Divide the winning sum by `k + 1`. A window containing just 4 has sum
4 and width 1. Using a divisor of 2 cuts its average in half.

For `FindMaxAverage([4], 1)`, the runtime exercise requires `4.0` from the original and `2.0` from the edited copy in both languages.

```sh
python3 -B examples/algorithms/check-steps.py --only MaxAverage
```

### Another experiment

Initialize `best` to zero. For `[-3, -2]` with width 1, the method returns
zero even though the best window holds −2. No real window can witness
the invented score.

[Learning path](learning-path.md#level-2) · [Study plan](study-plan.md)
