# 2462. Total Cost to Hire K Workers

**Proved at 32 and 64 bits** · [Level 5 · Induction and strategy](learning-path.md#level-5) · [Problem](https://leetcode.com/problems/total-cost-to-hire-k-workers/)

With costs `[4, 1, 5]` and one candidate at each end, hire 4 first. The middle cost 1 then becomes eligible. Two hires cost 5.

[C# solution](../../examples/algorithms/TotalCost/Solution.cs) · [C# proof](../../examples/algorithms/TotalCost/Proof.cs) · [F# solution](../../examples/algorithms/TotalCost/Solution.fs) · [F# proof](../../examples/algorithms/TotalCost/Proof.fs) · [Runtime tests](../../examples/algorithms/TotalCost/Program.cs)

- **Inputs** — 1–100,000 costs in 1–100,000. The hire count and candidate width each range from one through the length.
- **Checked by** `HiringCost` — The total matches repeated selection of the cheapest eligible worker, breaking ties by earlier position.
- **Model** — Priority queues order by cost then original index. Overlapping windows count each worker once.
- **Limit** — Equal totals can hide different hiring orders. The separate queue checks examine the choice of worker.
- **Mutation** — Stop refilling when the cursors meet. The last unseen worker is skipped.

<!-- paired source -->

## Track eligibility separately from cost

| Round | Left candidate | Unseen | Right candidate | Paid so far |
| --- | --- | --- | --- | --- |
| Before hiring | 4 | 1 | 5 | 0 |
| After hiring 4 | 1 | empty | 5 | 4 |
| After hiring 1 | empty | empty | 5 | 5 |

An unseen worker can cost less than either candidate. First prove who
may enter the comparison, then compare cost and original position.

`HiringCost` calls the public method for every legal hire count and
window size. The array has 1 to 100,000 entries and each cost is between
1 and 100,000 inclusive. The proof compares the total with
[repeated minimum selection](../reference/collections.md#repeated-minimum-selection)
on the original array. A worker is eligible if fewer than `candidates`
workers remain before or after that worker. The earlier position wins a tie.

The initial queues cover the first and last groups without duplicating
workers where they overlap. At each round the remaining workers in
original order consist of the left group, the unseen interval and the
right group. Removing an entry preserves the relative order of survivors.
The framework priority queue orders each group by cost and original
index. The proof checks that the selected worker beats both heads.

The loop removes exactly that worker, leaves the other entries intact
and adds the worker's cost once. If the unseen interval is nonempty,
the winning side gains exactly its nearest unseen worker. Otherwise
all remaining workers are already eligible. The number of rounds left
decreases by one. The final sum fits in `long` even at 10¹⁰.

`FirstHire` checks the first price independently against all eligible
costs. `WindowWinner` checks the actual removal and refill with an
arbitrary competing index, including cases where one queue is empty.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `DisjointWindows`, `HiringCost` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py TotalCost
python3 examples/algorithms/check.py --fsharp TotalCost
python3 -B examples/algorithms/check-steps.py --only TotalCost
```

[Learning path](learning-path.md#level-5) · [Study plan](study-plan.md)
