# 1004. Max Consecutive Ones III

**Proved at 32 and 64 bits** · [Level 2 · Every position](learning-path.md#level-2) · Sliding window · [Problem](https://leetcode.com/problems/max-consecutive-ones-iii/)

For `[1, 1, 0, 0]` with one flip, the best length is 3. The final
three entries cost two flips. How can an algorithm return the length
of its final window and still be right?

[C# solution](../../examples/algorithms/LongestOnes/Solution.cs) · [C# proof](../../examples/algorithms/LongestOnes/Proof.cs) · [F# solution](../../examples/algorithms/LongestOnes/Solution.fs) · [F# proof](../../examples/algorithms/LongestOnes/Proof.fs) · [Runtime tests](../../examples/algorithms/LongestOnes/Program.cs)

- **Inputs** — 1–100,000 binary entries and a flip budget from zero through the length.
- **Checked by** `LongestAffordable` — The reported length is achievable and bounds every interval with at most that many zeroes.
- **Model** — A flip changes one zero into a one. The comparison ranges over contiguous intervals.
- **Limit** — The check allows unused flips and does not require particular flip positions.
- **Mutation** — Slide as soon as the budget is reached. With one flip, `[1, 0, 1]` then scores 1 instead of 3.

<!-- paired source -->

## Keep the record length

Each new entry gives us a chance to beat the record by one. If that
larger window costs too much, advance the left edge **once**. The width
then stays at the previous record. The new interval may still be over
budget, so the proof remembers where the last successful expansion occurred.

```csharp
if (nums[right] == 0) zeroes++;
if (zeroes > k)
{
    if (nums[left] == 0) zeroes--;
    left++;
}
```

| Entries seen | Current interval | Zeroes | Witness for the record |
| --- | --- | --- | --- |
| 1 | [0, 1) | 0 | [0, 1) |
| 2 | [0, 2) | 0 | [0, 2) |
| 3 | [0, 3) | 1 | [0, 3) |
| 4 | [1, 4) | 2 | [0, 3) |

The initial witness is the empty interval. That handles an all-zero
input with no flips. The record never shrinks, so the final width
`nums.Length - left` is the largest width the scan achieved.

## Rule out a missed opportunity

Choose any interval `[a, b)`. Counting its zeroes directly tells us the
number of flips it needs. A valid answer must be at least as long as this
interval whenever it fits the budget.

```csharp
int cost = nums.AsSpan(a, b - a).Count(0);
int length = new Solution().LongestOnes(nums, k);
return 0 <= length && length <= nums.Length &&
    (cost > k || length >= b - a) &&
    Contract.Exists(0, nums.Length - length + 1, start =>
        nums.AsSpan(start, length).Count(0) <= k);
```

The last line rules out an answer that is too large. It asks for **some**
affordable slice of the reported length. The exclusive upper bound includes
the final possible start, `nums.Length - length`. For length zero even the
empty slice at the end is legal.

DotNetProve checks two facts about the
[variable-width window](../topics/loops.md#variable-width-windows).
If the left edge passes `a` before we finish reading the competitor,
the scan has already seen too many zeroes since `a`. Later entries cannot
undo that cost. When the scan reaches `b`, the record must therefore
beat or tie every affordable competitor ending there. The record never
shrinks, so this comparison remains true at the end.

The solution uses constant extra space and linear time. The slice counts
and search for a winning interval appear only in the spec.

## Reproduce the result

Use the [repository setup](index.md#run-a-proof).

```sh
python3 examples/algorithms/check.py LongestOnes
python3 examples/algorithms/check.py --fsharp LongestOnes
```

```text
98308 tests passed.
LongestOnes proved at 32, 64 bits — LongestAffordable
```

The proof covers binary arrays of lengths 1 through 100,000 and every
budget from zero through the array length. The tests enumerate all
intervals and budgets for every binary array through length 12, plus
four length-100,000 cases.

## Try a mistake

Change `zeroes > k` to `zeroes >= k`. For `[1, 0, 1]` with one flip,
the scan reports 1 even though all three entries fit. Both widths find
a false return with the original spec. Try `[0]` with one flip to see
the bug in a single iteration. Reaching the budget is still legal.

For `LongestOnes([1, 0, 1], 1)`, the runtime exercise requires `3` from the original and `1` from the edited copy in both languages.

```sh
python3 -B examples/algorithms/check-steps.py --only LongestOnes
```

[Learning path](learning-path.md#level-2) · [Study plan](study-plan.md)
