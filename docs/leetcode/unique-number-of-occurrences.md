# 1207. Unique Number of Occurrences

**Proved at 32 and 64 bits** · [Level 2 · Every position](learning-path.md#level-2) · Hash map / set · [Problem](https://leetcode.com/problems/unique-number-of-occurrences/)

In `[1, 2, 2, 1, 1, 3]`, the counts are 3, 2 and 1. The answer is
`true`. In `[1, 2]`, both counts are 1, so the answer is `false`.
Numbers missing from the array do not compete for frequency zero.

[C# solution](../../examples/algorithms/UniqueOccurrences/Solution.cs) · [C# proof](../../examples/algorithms/UniqueOccurrences/Proof.cs) · [F# solution](../../examples/algorithms/UniqueOccurrences/Solution.fs) · [F# proof](../../examples/algorithms/UniqueOccurrences/Proof.fs) · [Runtime tests](../../examples/algorithms/UniqueOccurrences/Program.cs)

- **Inputs** — 1–1,000 integers in −1,000…1,000.
- **Checked by** `DistinctFrequencies` — The result is true exactly when distinct values present in the input have different counts.
- **Model** — The reference compares frequencies of distinct keys in the bounded value range.
- **Limit** — Zero frequencies of absent values must be ignored.
- **Mutation** — Reject the first value with a given frequency. Even a one-element array fails.

<!-- paired source -->

## Give each frequency an owner

The first pass adds 1,000 to each input. That maps −1,000 to slot 0
and 1,000 to slot 2,000. The second pass uses each positive count as
an index into `owner`. Zero means nobody has claimed the frequency.
Store the slot **plus one** to keep this convention even for slot zero.

| Input value | Slot | Frequency for `[1, 2]` | What happens |
| --- | --- | --- | --- |
| 1 | 1,001 | 1 | Store 1,002 in `owner[1]`. |
| 2 | 1,002 | 1 | Find the earlier owner and return `false`. |

## Check that the counts are real

The proof asks about one value at a time. Each slot counts the occurrences
of its key in the original array. This is the inverse of the solution's
index calculation. For example, slot 1,001 asks how often 1 appears.

```csharp
static int[] Frequencies(int[] input)
{
    var counts = new int[2001];
    for (int i = 0; i < counts.Length; i++)
        counts[i] = input.AsSpan().Count(-1000 + i);
    return counts;
}
```

The implementation starts with a fresh array. For any slot, the prover checks that the next input adds one if
it maps to that slot and leaves the count unchanged otherwise. So every
count lies between zero and the number of processed inputs. This explains
why `arr.Length + 1` slots suffice for `owner`.

## Prove both possible answers

The spec compares each nonzero count to every earlier one. The inner
range ends just before `i`, so no slot is compared with itself.

```csharp
bool distinct = Contract.ForAll(0, counts.Length, i =>
    counts[i] == 0 || Contract.ForAll(0, i, j => counts[j] != counts[i]));
return result == distinct;
```

How can a linear scan prove a statement about every pair? The prover
[infers two facts about the owner table](../topics/loops.md#frequency-tables).

- Every claimed frequency points back to an earlier slot with that frequency.
  Finding a claim therefore gives two distinct slots with the same count.
- Every earlier slot with a positive frequency owns it. Two such slots
  cannot share one frequency because the same entry would have to point
  back to both.

The first fact justifies the early `false`. The second justifies the final
`true`. Neither the pairwise comparison nor any trace array is needed
in the solution.

## Reproduce the result

Use the [repository setup](index.md#run-a-proof).

```sh
python3 examples/algorithms/check.py UniqueOccurrences
python3 examples/algorithms/check.py --fsharp UniqueOccurrences
```

```text
21849 tests passed.
UniqueOccurrences proved at 32, 64 bits — DistinctFrequencies
```

The proof covers 1 to 1,000 inputs and checks termination, arithmetic and
array accesses. Tests compare with grouped counts on all arrays of
lengths 1 through 7 over `{-1000, -1, 0, 1000}`, three examples and
two maximum-length inputs.

## Try a mistake

Reject an unclaimed frequency instead of a repeated one. With `[4]`,
the first and only value occurs once. Its frequency has no previous owner,
so the edited check rejects a valid input.

For `UniqueOccurrences([4])`, the runtime exercise requires `true` from the original and `false` from the edited copy in both languages.

```sh
python3 -B examples/algorithms/check-steps.py --only UniqueOccurrences
```

### Another experiment

Change `arr[i] + 1000` to `arr[i] + 1001` in `Profile`. The legal input
`[1000]` now selects slot 2,001, one past the end of the table. Both
widths report an out-of-range access. In the witness, the little-endian
bytes `E8 03 00 00` represent 1,000.

[Learning path](learning-path.md#level-2) · [Study plan](study-plan.md)
