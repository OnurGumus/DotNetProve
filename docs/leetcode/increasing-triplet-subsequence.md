# 334. Increasing Triplet Subsequence

**Proved at 32 and 64 bits** · [Level 3 · Optimality and choices](learning-path.md#level-3) · Array and string · [Problem](https://leetcode.com/problems/increasing-triplet-subsequence/)

Look at `[2, 4, 1, 5]`. After we read `1`, the smallest value is `1`
and the best pair ends at `4`. But `1` comes **after** `4`. How can the
next value `5` complete a triplet?

[C# solution](../../examples/algorithms/IncreasingTriplet/Solution.cs) · [C# proof](../../examples/algorithms/IncreasingTriplet/Proof.cs) · [F# solution](../../examples/algorithms/IncreasingTriplet/Solution.fs) · [F# proof](../../examples/algorithms/IncreasingTriplet/Proof.fs) · [Runtime tests](../../examples/algorithms/IncreasingTriplet/Program.cs)

- **Inputs** — 1–500,000 signed 32-bit integers, including duplicates and both extremes.
- **Checked by** `ExactlyWhenPresent` — The result is true exactly when three strictly increasing values occur at increasing indices.
- **Model** — Independent searches compare values directly. Equal values cannot advance a strict chain.
- **Limit** — The Boolean result supplies no indices or count of triples.
- **Mutation** — Use a strict comparison for the middle value. A second 2 in `[1, 2, 2]` can then look like a third, larger value.

<!-- paired source -->

## Remember what each number means

```csharp
if (x <= smallest) smallest = x;
else if (x <= middle) middle = x;
else return true;
```

`smallest` is the smallest value seen so far. `middle` is the smallest
known ending value of a strictly increasing pair. The pair keeps its
original partner even when the minimum changes.

| Read | Smallest so far | Pair represented by the second value |
| --- | --- | --- |
| 2 | 2 | None |
| 4 | 2 | 2, 4 |
| 1 | 1 | 2, 4 |
| 5 | 1 | 2, 4 now extends to 2, 4, 5 |

Both values start at `int.MaxValue`. An input can equal that value.
A pair ending there can never extend to a larger integer, so the proof
only needs a recorded partner when `middle < int.MaxValue`.

## Choose the middle position first

For each possible middle index `j`, ask two independent questions.
Is there a smaller value strictly before it? Is there a larger value
strictly after it? If both answers are yes for **the same** `j`, the
three indices are already in the right order.

```csharp
bool expected = Contract.Exists(0, nums.Length, j =>
    Contract.Exists(0, j, i => nums[i] < nums[j]) &&
    Contract.Exists(j + 1, nums.Length, k => nums[j] < nums[k]));
return new Solution().IncreasingTriplet(nums) == expected;
```

The end of each range is exclusive. At index zero the first search is
empty. At the last index the second search is empty. This handles inputs
of length one or two without special cases. Comparing the Boolean answers
checks both directions.

## A true answer needs a witness

When the scan improves `middle`, DotNetProve checks that the current
value can pair with a real earlier position. When only `smallest`
changes, the old pair still qualifies. In the example, the two positions
for the pair remain 0 and 1 even after the scan reads index 2.
At index 3, the value 5 extends that pair.

The [inferred loop facts](../topics/loops.md#ordered-subsequences)
keep this evidence inside the prover. The solution stores just the
two values and a loop index, taking linear time and constant space.

## A false answer must rule out every witness

Suppose that indices `a < b < c` form an increasing triplet. After
reading `a`, the running minimum is at most `nums[a]`. When the scan
reads `b`, its value is larger than that minimum. The scan can establish
a pair ending there, or a pair with an equal or lower endpoint already
exists. Either way, `middle <= nums[b]` if the search continues.

By `c`, the current value must exceed both thresholds, forcing a true
return. Reaching the end with a false answer therefore rules out every
such choice of indices.

## Reproduce the result

Use the [repository setup](index.md#run-a-proof).

```sh
python3 examples/algorithms/check.py IncreasingTriplet
python3 examples/algorithms/check.py --fsharp IncreasingTriplet
```

```text
97661 tests passed.
IncreasingTriplet proved at 32, 64 bits — ExactlyWhenPresent
```

The runtime oracle tries all index triples on arrays of length 1 through
7 over −2 through 2. Six further tests include signed integer extremes
and length-500,000 inputs. The proof covers lengths 1 through 500,000
and every signed 32-bit value. Comparing directly avoids overflow from
subtracting one value from another.

## Try a mistake

Replace the first `<=` with `<`. On `[1, 1, 2]` the second `1` is now allowed
to end a pair. The method says true, but the two ones violate the strict
comparison. The prover finds a false return from the spec at both widths.
It replays the scan from entry to confirm the error, so the example
does not need to supply the failing input.

Now restore the first comparison and change only the second to `<`.
Try `[0, int.MaxValue]`. There are only two entries, yet the changed
method returns true. The second value ties the initial `middle`, so
it falls through both tests. This is why even the initial extreme
needs the equality case.

The edit must refute `ExactlyWhenPresent` in both languages at 32 and 64 bits.

```sh
python3 -B examples/algorithms/check-steps.py --only IncreasingTriplet
```

[Learning path](learning-path.md#level-3) · [Study plan](study-plan.md)
