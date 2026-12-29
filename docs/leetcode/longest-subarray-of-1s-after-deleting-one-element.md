# 1493. Longest Subarray of 1's After Deleting One Element

**Proved at 32 and 64 bits** · [Level 2 · Every position](learning-path.md#level-2) · Sliding window · [Problem](https://leetcode.com/problems/longest-subarray-of-1s-after-deleting-one-element/)

For `[1, 1, 0, 1]`, removing the zero joins two runs into a run of three.
For `[1, 1, 1]`, one of those ones must go. Both cases follow the same
rule. Find an interval with at most one zero, then subtract one from
its length.

[C# solution](../../examples/algorithms/DeleteOne/Solution.cs) · [C# proof](../../examples/algorithms/DeleteOne/Proof.cs) · [F# solution](../../examples/algorithms/DeleteOne/Solution.fs) · [F# proof](../../examples/algorithms/DeleteOne/Proof.fs) · [Runtime tests](../../examples/algorithms/DeleteOne/Program.cs)

- **Inputs** — A nonempty binary array of at most 100,000 entries.
- **Checked by** `ExactlyOneDeletion` — The answer is the longest run of ones obtainable after exactly one deletion.
- **Model** — An interval with at most one zero contributes its length minus one, even for all ones.
- **Limit** — Allowing zero deletions changes the answer on all-one arrays.
- **Mutation** — Count the full window. This keeps the position that must be deleted.

<!-- paired source -->

## Why the interval model covers every deletion

If the deleted entry lies inside a resulting run's original span, put
that entry back to get an interval with at most one zero. If the deletion
lies outside, extend the original run by one neighbor and delete that
neighbor instead. Such a neighbor exists since at least one original
entry was outside the run. For a result of length zero, any singleton
interval works.

In the other direction, delete the interval's only zero, or any one if
there is no zero. All remaining entries in that interval form one run.
This explains why the proof can compare intervals with a deletion inside.

## Remember the previous zero

```csharp
if (nums[right] == 0)
{
    left = previous + 1;
    previous = right;
}
if (right - left >= best)
    best = right - left;
```

The interval includes `right`, so its length is `right - left + 1`.
The score subtracts the mandatory deletion. With `previous = -1`,
the first zero leaves `left` at zero. Each later zero moves the boundary
past its predecessor.

For example, in `[1, 0, 1, 0, 1]` the second zero is at index 3.
The old zero is at index 1, so `left` becomes 2. The new interval
`[2, 4)` contains just one zero. Any earlier start would include both.

## Prove both directions

```csharp
int cost = nums.AsSpan(a, b - a).Count(0);
int width = new Solution().LongestSubarray(nums) + 1;
return 1 <= width && width <= nums.Length &&
    (cost > 1 || width >= b - a) &&
    Contract.Exists(0, nums.Length - width + 1, start =>
        nums.AsSpan(start, width).Count(0) <= 1);
```

Adding one restores the deleted position. The spec compares this original
width with any nonempty interval `[a, b)` containing at most one zero.
Then it asks for an actual interval of that width. On `[0]`, a reported
run of zero is correct because the one-element slice qualifies. On
`[1, 1, 1]`, a reported run of three would require four original entries.

The same [window proof](../topics/loops.md#variable-width-windows) works
for [Max Consecutive Ones III](max-consecutive-ones-iii.md).
Here DotNetProve uses the saved zero to check why moving the left edge
cannot discard a longer valid interval. The solution takes linear time
and constant extra space.

## Reproduce the result

Use the [repository setup](index.md#run-a-proof).

```sh
python3 examples/algorithms/check.py DeleteOne
python3 examples/algorithms/check.py --fsharp DeleteOne
```

```text
32769 tests passed.
DeleteOne proved at 32, 64 bits — ExactlyOneDeletion
```

The proof covers every binary array of length 1 through 100,000. For
each binary array through length 14 the tests try every actual deletion
and measure the remaining runs. Three further tests use 100,000 entries.

## Try a mistake

Store `right - left + 1` as the score. On `[1, 1, 1]` this gives 3,
but every deletion leaves only 2. Both widths find a false return from
the spec. Even a single entry exposes the missing deletion.

The edit must refute `ExactlyOneDeletion` in both languages at 32 and 64 bits.

```sh
python3 -B examples/algorithms/check-steps.py --only DeleteOne
```

[Learning path](learning-path.md#level-2) · [Study plan](study-plan.md)
