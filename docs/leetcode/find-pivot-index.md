# 724. Find Pivot Index

**Proved at 32 and 64 bits** · [Level 2 · Every position](learning-path.md#level-2) · Prefix sum · [Problem](https://leetcode.com/problems/find-pivot-index/)

In `[1, -1, 0]`, the final index balances because both sides sum to
zero. In `[0, 0]`, **both** positions balance. A check that only compares
the two sums would accept the wrong answer of 1.

[C# solution](../../examples/algorithms/PivotIndex/Solution.cs) · [C# proof](../../examples/algorithms/PivotIndex/Proof.cs) · [F# solution](../../examples/algorithms/PivotIndex/Solution.fs) · [F# proof](../../examples/algorithms/PivotIndex/Proof.fs) · [Runtime tests](../../examples/algorithms/PivotIndex/Program.cs)

- **Inputs** — 1–10,000 integers in −1,000…1,000.
- **Checked by** `FirstPivot` — The answer is the first index with equal side sums, or −1 when none exists.
- **Model** — The two sums exclude the pivot. An empty side contributes zero.
- **Limit** — A later balancing index fails the first-index requirement.
- **Mutation** — Accept unequal sums. The only position in `[1]` has zero on both sides and is missed.

<!-- paired source -->

## Take the pivot out before comparing

The first pass adds every number to `right`. In the second pass, each
value leaves `right` before joining `left`. The balance test happens
between those two operations.

| Index in `[1, 7, 3, 6, 5, 6]` | Left sum | Excluded value | Right sum | Action |
| --- | --- | --- | --- | --- |
| 0 | 0 | 1 | 27 | Continue |
| 1 | 1 | 7 | 20 | Continue |
| 2 | 8 | 3 | 17 | Continue |
| 3 | 11 | 6 | 11 | Return 3 |

## Describe both sides with one table

The spec builds [prefix sums](../topics/loops.md#signed-prefix-sums)
before calling the solution. Slot zero holds zero and slot `i` contains
the sum of everything strictly before index `i`. For the example above
the table is `[0, 1, 8, 11, 17, 22, 28]`.

```csharp
static bool Balanced(int[] sums, int i) =>
    sums[i] == (long)sums[sums.Length - 1] - sums[i + 1];
```

At index 3, the left side is `sums[3]`, or 11. Subtracting `sums[4]`
from 28 removes the left side **and** the pivot, leaving 11 on the right.
The same formula gives zero for an empty side. Widening the total makes
the subtraction safe for any two `int` values.

## Rule out earlier ties

```csharp
return (result == -1 || 0 <= result && result < nums.Length && Balanced(sums, result)) &&
    Contract.ForAll(0, result == -1 ? nums.Length : result, i => !Balanced(sums, i));
```

The first line checks the returned index whenever there is one. The second
line checks every index the scan passed. Returning 1 on `[0, 0]` passes
the first line and fails the second at index zero. Returning −1 puts the
entire array in the range, so even one balancing index refutes the answer.

DotNetProve connects `left` and `right` to the same table before each
iteration. It checks that the continuing branch adds exactly one more
failed comparison to the prefix. The solution never sees the table.

## Reproduce the result

Use the [repository setup](index.md#run-a-proof).

```sh
python3 examples/algorithms/check.py PivotIndex
python3 examples/algorithms/check.py --fsharp PivotIndex
```

```text
97661 tests passed.
PivotIndex proved at 32, 64 bits — FirstPivot
```

The proof covers lengths 1 through 10,000 and values from −1,000
through 1,000. It also checks termination, array accesses and overflow.
Both passes use constant extra space in the submission. Only the proof
build keeps the table.

The tests sum the slices on each side independently for all arrays of
lengths 1 through 7 over `{-2, -1, 0, 1, 2}`. Six more cases check
examples, ties and large positive and negative totals.

## Try a mistake

Accept unequal left and right sums. For `[1]` both sides are empty,
so their sums are equal. The edited scan skips the only possible pivot.

For `PivotIndex([1])`, the runtime exercise requires `0` from the original and `-1` from the edited copy in both languages.

```sh
python3 -B examples/algorithms/check-steps.py --only PivotIndex
```

### Check a missed first pivot separately

Change the test to `if (left == right && i != 0)`. On `[0, 0]` this
returns 1. Both sides still sum to zero, but the loop has passed a
balanced candidate at index zero.

Run the [deliberate mistake](../../examples/algorithms/PivotIndex/check-mistake.py)
in a temporary project with the original spec.

```sh
python3 examples/algorithms/PivotIndex/check-mistake.py
```

Both widths report a false return from the spec. The script also runs
the changed solution on `[0]` and `[0, 0]`. On the one-element input it
returns −1 even though both empty sides sum to zero. See the
[counterexample search](prover-gaps.md#finding-a-missed-first-pivot).

[Learning path](learning-path.md#level-2) · [Study plan](study-plan.md)
