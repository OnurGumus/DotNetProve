# 2215. Find the Difference of Two Arrays

**Proved at 32 and 64 bits** · [Level 2 · Every position](learning-path.md#level-2) · Hash map / set · [Problem](https://leetcode.com/problems/find-the-difference-of-two-arrays/)

For `[1, 2, 3, 3]` and `[1, 1, 2, 2]`, the answer is `[[3], []]`.
The two copies of 3 earn one entry. The two copies of 1 in the second
input earn none because 1 also appears in the first.

[C# solution](../../examples/algorithms/FindDifference/Solution.cs) · [C# proof](../../examples/algorithms/FindDifference/Proof.cs) · [F# solution](../../examples/algorithms/FindDifference/Solution.fs) · [F# proof](../../examples/algorithms/FindDifference/Proof.fs) · [Runtime tests](../../examples/algorithms/FindDifference/Program.cs)

- **Inputs** — Two arrays of 1–1,000 integers each, with values in −1,000…1,000.
- **Checked by** `BothDifferences` — The two output rows contain exactly the distinct values exclusive to each respective input.
- **Model** — An arbitrary value tests membership in both directions. Strict row order excludes duplicates.
- **Limit** — The implementation promises increasing rows even though the problem allows other orders.
- **Mutation** — Add the lookup offset during reconstruction. A stored zero comes back as 2,000.

<!-- paired source -->

## Turn a value into a slot

Each input has 1 to 1,000 elements between −1,000 and 1,000. Adding
1,000 maps every possible value into a table of 2,001 flags. Setting
one flag twice has the same effect as setting it once.

The solution takes the usual two arrays. The proof chooses an arbitrary
`value` in the same range and describes its membership before calling the
solution.

```csharp
bool a = nums1.AsSpan().Count(value) > 0;
bool b = nums2.AsSpan().Count(value) > 0;
```

The [presence table rule](../topics/loops.md#presence-tables) connects
these counts to the writes in `Mark`. Initially every flag is false.
Processing another copy of `value` sets its flag to true. Any other
integer maps to a different slot and leaves that flag alone. This is
why a positive count and a set flag agree after every prefix.

## Why membership alone misses a bug

The output `[3, 3]` would pass a check that asks only whether 3 occurs.
The proof uses the order in which `Only` scans the flags. Each accepted
slot contributes its index minus 1,000. The next accepted index must be
larger, so the values are strictly increasing even if some slots are skipped.

| Question | What the proof checks |
| --- | --- |
| Could a value be missing? | Every value present on the first side and absent on the second occurs in the first row. |
| Could a wrong value slip in? | Every entry is in range, and membership works in both directions for every value in that range. |
| Could a value appear twice? | Each entry after the first is greater than its predecessor. |

## Check the public result

The [collection model](../reference/collections.md#read-only-views)
follows the two arrays through the returned `IList<IList<int>>`.
The proof checks that there are exactly two rows. It calls `ExactRow`
with `a && !b` for row zero and `b && !a` for row one.

```csharp
static bool ExactRow(IList<int> row, int value, bool belongs) =>
    Contract.Exists(0, row.Count, i => row[i] == value) == belongs &&
    Contract.ForAll(0, row.Count, i => -1000 <= row[i] && row[i] <= 1000 &&
        (i == 0 || row[i - 1] < row[i]));
```

For an empty row, the existential check is false and the universal check
is true. For a nonempty row, the guard `i == 0` protects the first entry
from a read at index −1. LeetCode allows any order. This proof establishes
the stronger ordering guarantee of this implementation.

## Reproduce the result

Use the [repository setup](index.md#run-a-proof).

```sh
python3 examples/algorithms/check.py FindDifference
python3 examples/algorithms/check.py --fsharp FindDifference
```

```text
14404 tests passed.
FindDifference proved at 32, 64 bits — BothDifferences
```

The proof includes identical inputs, even two references to one array.
The tests compare against LINQ set differences. Sorting both sides makes
the checks independent of output order while preserving duplicates.
The harness pairs every array of lengths 1 through 4 over `{-1, 0, 1}`
with every other array and itself, then checks four larger or boundary cases.

## Try a mistake

Add the offset when converting a table slot back to an input value.
Zero occupies slot 1,000. Adding another 1,000 produces 2,000 in the
first output row.

For `FindDifference([0], [1])[0][0]`, the runtime exercise requires `0` from the original and `2000` from the edited copy in both languages.

```sh
python3 -B examples/algorithms/check-steps.py --only FindDifference
```

### Another experiment

Swap the two rows in the return statement. Both widths reject the
changed method. With `[-999]` and `[-1000, -1000]` it returns
`[[-1000], [-999]]` instead of `[[-999], [-1000]]`.
Each row is still free of duplicates, but both directions are wrong.

[Learning path](learning-path.md#level-2) · [Study plan](study-plan.md)
