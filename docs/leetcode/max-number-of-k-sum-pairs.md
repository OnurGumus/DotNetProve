# 1679. Max Number of K-Sum Pairs

**Proved at 32 and 64 bits** · [Level 3 · Optimality and choices](learning-path.md#level-3) · Two pointers · [Problem](https://leetcode.com/problems/max-number-of-k-sum-pairs/)

With a target of 6, the values `2` and `4` can pair only with each other.
The value `3` is its own partner. How can we count both kinds of pairs
without reusing an index?

[C# solution](../../examples/algorithms/KSumPairs/Solution.cs) · [C# proof](../../examples/algorithms/KSumPairs/Proof.cs) · [F# solution](../../examples/algorithms/KSumPairs/Solution.fs) · [F# proof](../../examples/algorithms/KSumPairs/Proof.fs) · [Runtime tests](../../examples/algorithms/KSumPairs/Program.cs)

- **Inputs** — 1–100,000 entries. Values and target are each 1–1,000,000,000.
- **Checked by** `MaximumPairs` — The count equals the maximum number of disjoint pairs with the target sum.
- **Model** — Complementary frequencies limit the number of pairs. Two equal partners consume two copies.
- **Limit** — The count gives no pairing or removal order.
- **Mutation** — Look up the sum instead of the complement. Two copies of 3 no longer match.

<!-- paired source -->

## Save only unmatched occurrences

Each value has one possible partner, `k - value`. When that partner is
waiting, use one copy and increase the pair count. Otherwise save the
current value. Looking up the partner **before** saving the new arrival
keeps an index from pairing with itself.

```csharp
if (waiting.TryGetValue(partner, out int available) && available > 0)
{
    waiting[partner] = available - 1;
    pairs++;
}
else
{
    waiting.TryGetValue(value, out int copies);
    waiting[value] = copies + 1;
}
```

For target 6, trace the arrivals in `[4, 3, 2, 3, 2]`. The table lists
only positive counts. A key can remain in the dictionary with count zero,
which explains the `available > 0` check.

| Arrival | Partner | Waiting after this step | Pairs |
| --- | --- | --- | --- |
| 4 | 2 | 4 | 0 |
| 3 | 3 | 4, 3 | 0 |
| 2 | 4 | 3 | 1 |
| 3 | 3 | empty | 2 |
| 2 | 4 | 2 | 2 |

The scan leaves the input unchanged. It takes expected linear time and
uses at most one dictionary entry per distinct value. The study plan
lists this problem under Two Pointers, but the dictionary lets us keep
the original order.

## What makes the count optimal?

With two distinct values, each pair needs one of each. We can pair
every copy of the scarcer value, giving exactly `Math.Min(a, b)` pairs.
When the values coincide, we can form exactly `a / 2` pairs, rounded
down. Two different groups cannot share an index.

The proof counts occurrences in the prefix **before** the new arrival.
It computes the change in the best possible number of pairs for that
arrival's group. All other groups keep their previous optimum.

```csharp
var prefix = nums.AsSpan(0, i);
int copies = prefix.Count(value);
if (value == partner) return (copies + 1) / 2 - copies / 2;
int others = prefix.Count(partner);
return Math.Min(copies + 1, others) - Math.Min(copies, others);
```

For example, when the second `3` arrives, the gain is `2 / 2 - 1 / 2`,
which is one. The final `2` increases the supply of twos from one to two,
but there is still only one four. Its gain is zero.

## Connect the scan to the proof

`Optima` starts with zero and adds these gains in a separate table.
Its two invariants check the running bounds and the recurrence for every
completed entry. The table lives only in the proof.

```csharp
var best = Optima(nums, k);
return new Solution().MaxOperations(nums, k) == best[nums.Length];
```

The [dictionary loop checker](../topics/loops.md#counting-disjoint-pairs)
checks that the running answer equals `best[i]` before every step.
It also checks the number waiting for any key. For distinct partners
this is the excess of its frequency over its partner's, or zero if the
partner is more common. For an equal partner it is the frequency modulo
two. These facts explain why consuming one waiting copy is always safe.

## Reproduce the result

Use the [repository setup](index.md#run-a-proof).

```sh
python3 examples/algorithms/check.py KSumPairs
python3 examples/algorithms/check.py --fsharp KSumPairs
```

```text
174755 tests passed.
KSumPairs proved at 32, 64 bits — MaximumPairs
```

The proof covers lengths 1 through 100,000. Both the input values and
the target range from 1 through 1,000,000,000. A [short witness search](prover-gaps.md#finding-an-input-for-a-dictionary-loop)
helps the prover establish that the assumptions admit a real input.
The tests try all arrays
of lengths 1 through 7 over 1 through 4 with targets 1 through 8, plus
three boundary cases. The small-input oracle recursively tries leaving
an index unused and pairing it with every possible partner.

## Try a mistake

Look up `k + value` instead of `k - value`. At the second 3 with target 6,
the edited scan looks for 9. It misses the waiting 3 that completes the pair.

For `MaxOperations([3, 3], 6)`, the runtime exercise requires `1` from the original and `0` from the edited copy in both languages.

```sh
python3 -B examples/algorithms/check-steps.py --only KSumPairs
```

### Another experiment

Replace `waiting[partner] = available - 1;` with
`waiting[partner] = available;`. For `[3, 3, 3]` and target 6 the
broken method returns two. Only one pair is possible. Replaying the
scan from entry finds a three-element counterexample at each width.

[Learning path](learning-path.md#level-3) · [Study plan](study-plan.md)
