# 283. Move Zeroes

**Proved at 32 and 64 bits** · [Level 2 · Every position](learning-path.md#level-2) · Two pointers · [Problem](https://leetcode.com/problems/move-zeroes/)

For `[0, 4, 0, -2, 4]`, both copies of `4` must survive. Checking which
values occur would also accept `[4, 4, -2, 0, 0]`. How can we express the
order of individual occurrences?

[C# solution](../../examples/algorithms/MoveZeroes/Solution.cs) · [C# proof](../../examples/algorithms/MoveZeroes/Proof.cs) · [F# solution](../../examples/algorithms/MoveZeroes/Solution.fs) · [F# proof](../../examples/algorithms/MoveZeroes/Proof.fs) · [Runtime tests](../../examples/algorithms/MoveZeroes/Program.cs)

- **Inputs** — 1–10,000 signed 32-bit integers, including repeated values.
- **Checked by** `StableOrder` — Every nonzero occurrence reaches its stable rank and every remaining slot becomes zero.
- **Model** — Counting original zeroes before a position determines its rank before any writes.
- **Limit** — The final contents give no upper bound on the number of writes.
- **Mutation** — Fill a vacated slot with 1. Moving the 3 in `[0, 3]` leaves a nonzero tail.

<!-- paired source -->

## Keep a gap of zeroes

At the start of each iteration, `read` points to the next unexamined
element. The first `write` slots contain the nonzero elements seen so far.
Every slot between `write` and `read` is zero.

```csharp
if (nums[read] == 0) continue;
if (write != read)
{
    nums[write] = nums[read];
    nums[read] = 0;
}
write++;
```

A zero widens the gap. A nonzero value moves into its first slot and
leaves a zero behind. If the gap is empty, the value is already in place.
The scan takes linear time and uses constant extra space.

## Count earlier nonzero values

Define the rank of position `k` as the number of nonzero values strictly before input
position `k`. Each nonzero occurrence belongs at precisely that index.

| Input position | Original value | Rank before it | Destination |
| --- | --- | --- | --- |
| 0 | 0 | 0 | — |
| 1 | 4 | 0 | 0 |
| 2 | 0 | 1 | — |
| 3 | −2 | 1 | 1 |
| 4 | 4 | 2 | 2 |

There are `k` positions before `k`. Subtract the zeroes among them to
get the destination. For the second `4`, that gives `4 - 2 = 2`.
Apply the same calculation to the whole input to find the start of
the zero suffix. Save both numbers **before** the array changes.

```csharp
int original = nums[k];
int rank = k - nums.AsSpan(0, k).Count(0);
int count = nums.Length - nums.AsSpan().Count(0);

new Solution().MoveZeroes(nums);
```

The proof can pick any valid `k`. When the original value is nonzero,
it checks that `rank` is in the packed prefix and that `nums[rank]`
holds that value. It also uses `k` as an output position. If `k >= count`,
the value there must be zero. In this example that checks slots 3 and 4,
even though the original `4` at slot 4 has moved to slot 2.

## How the prover follows a move

The [loop rule](../topics/loops.md#stable-in-place-compaction) checks
that the unread suffix is unchanged and that `write` counts the nonzero
entries already read. When `read` reaches a nonzero entry at `k`,
`write` is exactly its rank. Advancing `write` puts that destination
behind the next free slot, where later moves must preserve it.
The solution has the same one-argument method in both builds.

## Reproduce the result

Use the [repository setup](index.md#run-a-proof).

```sh
python3 examples/algorithms/check.py MoveZeroes
python3 examples/algorithms/check.py --fsharp MoveZeroes
```

```text
97660 tests passed.
MoveZeroes proved at 32, 64 bits — StableOrder
```

The proof covers lengths 1 through 10,000 and every signed 32-bit value.
The tests compare with a stable partition for every array of lengths 1
through 7 over −2 through 2, plus five examples and boundary cases.

## Try a mistake

Write 1 into the vacated slot after moving a nonzero value. Moving the
3 in `[0, 3]` now gives `[3, 1]`. The order of nonzero inputs survived,
but the tail should contain a zero.

The edit must refute `StableOrder` in both languages at 32 and 64 bits.

```sh
python3 -B examples/algorithms/check-steps.py --only MoveZeroes
```

### Another experiment

Change `write != read` to `write <= read`. On `[7]` the second write clears
the same slot that received the first write. The result is `[0]`. The
checkout prover finds counterexamples to `StableOrder` at both widths.

[Learning path](learning-path.md#level-2) · [Study plan](study-plan.md)
