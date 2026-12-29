# 605. Can Place Flowers

**Proved at 32 and 64 bits** · [Level 3 · Optimality and choices](learning-path.md#level-3) · Array and string · [Problem](https://leetcode.com/problems/can-place-flowers/)

Consider `[0, 0, 0]`. Planting in the middle leaves no space for another
flower. Starting at the left end lets us use both ends. Why does planting
at the first opportunity always work?

[C# solution](../../examples/algorithms/CanPlaceFlowers/Solution.cs) · [C# proof](../../examples/algorithms/CanPlaceFlowers/Proof.cs) · [F# solution](../../examples/algorithms/CanPlaceFlowers/Solution.fs) · [F# proof](../../examples/algorithms/CanPlaceFlowers/Proof.fs) · [Runtime tests](../../examples/algorithms/CanPlaceFlowers/Program.cs)

- **Inputs** — 1–20,000 binary plots with no adjacent flowers and a request from zero to the bed length.
- **Checked by** `FitsExactly` and `Unbeatable` — The answer is true exactly when enough new flowers fit without adjacency.
- **Model** — A prefix table computes capacity. Any legal competing placement must respect the original neighbors.
- **Limit** — The answer gives feasibility only. It need not identify a planting.
- **Mutation** — Require more free positions than requested. The exact fit for one flower fails.

<!-- paired source -->

## Trace the greedy choice

| Position | 0 | 1 | 2 | 3 | 4 |
| --- | --- | --- | --- | --- | --- |
| Before | flower | empty | empty | empty | flower |
| Decision | keep | blocked | plant | blocked | keep |

The middle is the first free slot. Moving a later legal planting left to
that slot leaves at least as much room on the right.

## Remember just one decision

```csharp
bool plant = !plantedLeft && flowerbed[i] == 0 &&
    (i == 0 || flowerbed[i - 1] == 0) &&
    (i + 1 == flowerbed.Length || flowerbed[i + 1] == 0);
if (plant) count++;
plantedLeft = plant;
```

The input shows where the original flowers are. Of all the flowers we
added earlier, only the one immediately to the left could block this
plot. The release method leaves the row unchanged, takes linear time
and uses constant extra space. It returns `count >= n`.

## Compute the capacity independently

The proof builds a table before calling the solution. Each entry
`best[i + 1]` gives the maximum number of additions in the first `i`
plots. Two initial zeroes cover the empty prefix and the missing neighbor
to the left of plot zero.

```csharp
int skip = best[i + 1];
best[i + 2] = Free(bed, i) ? Math.Max(skip, best[i] + 1) : skip;
```

Taking plot `i` rules out plot `i - 1`, so it adds one to the capacity
**two entries back**. The original flowers never move. Even when considering
a short prefix, `Free` still checks the original neighbor to its right.

For three empty plots, the table starts with two zeroes and grows as follows.

| Plot | Skip | Take | Capacity | Capacity rose |
| --- | --- | --- | --- | --- |
| 0 | 0 | 1 | 1 | Yes |
| 1 | 1 | 1 | 1 | No |
| 2 | 1 | 2 | 2 | Yes |

## Can we actually place that many?

`FitsExactly` checks that every step is flat or rises by one. A rise
must occur on a free plot immediately after a flat step. Planting at
the rises therefore gives a legal plan with exactly the final count.
In the example, plant at plots 0 and 2. If only one flower is requested,
either addition can be dropped.

The [loop checker](../topics/loops.md#rolling-prefix-totals) proposes two
relationships at the start of each iteration and verifies them against
the actual C# code.

```csharp
count == best[i + 1] &&
    plantedLeft == (best[i] < best[i + 1])
```

The Boolean remembers whether the last plot increased the count. At
plot 1 the two options tie. Greedy already planted at plot 0, so it
skips plot 1 and still matches the table. At the end, `FitsExactly`
requires the answer to equal `best[bed.Length + 1] >= n`.

## Could another plan fit more?

`Unbeatable` checks the table against any legal plan of additions,
represented by a Boolean array `chosen`. After the first `i` plots,
`other` counts that plan's additions.

```csharp
Prove.Invariant(0 <= other && other <= i && other <= best[i + 1]);
Prove.Invariant(other <= best[i] || (i > 0 && chosen[i - 1]));
```

If the plan skips the next plot, its count stays within the first bound.
If it takes the next plot, it must have skipped the previous one. The
second bound then gives `other <= best[i]`, so adding one still fits
the table's take option. No competitor can exceed the final capacity.

## Reproduce the result

Use the [repository setup](index.md#run-a-proof).

```sh
python3 examples/algorithms/check.py CanPlaceFlowers
python3 examples/algorithms/check.py --fsharp CanPlaceFlowers
```

```text
11240 tests passed.
CanPlaceFlowers proved at 32, 64 bits — FitsExactly, Unbeatable
```

The tests enumerate every legal starting and final row through length 12,
try every request, and check four long rows. The proofs cover binary rows
of length 1 through 20,000 with no adjacent original flowers. The request
ranges from zero through the row length. The checks include termination,
arithmetic and modeled exceptions assuming sufficient memory.

## Try a mistake

Remove `!plantedLeft &&` from the decision. On `[0, 0]` the original
neighbors look empty at both steps. The method now accepts a request
for two flowers even though they would touch. The prover also finds a
counterexample on three empty plots with a request for three flowers.

A second mistake leaves the loop correct. Change `count >= n` to
`count > n`. The method now rejects `[0]` with a request for one flower
and `[1]` with a request for zero. Both mistakes produce a false return
from `FitsExactly` at both widths.

For `CanPlaceFlowers([1, 0, 0, 0, 1], 1)`, the runtime exercise requires `true` from the original and `false` from the edited copy in both languages.

```sh
python3 -B examples/algorithms/check-steps.py --only CanPlaceFlowers
```

[Learning path](learning-path.md#level-3) · [Study plan](study-plan.md)
