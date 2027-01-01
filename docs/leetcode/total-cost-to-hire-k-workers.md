# 2462. Total Cost to Hire K Workers

**Proved at 32 and 64 bits** · [Level 5 · Induction and strategy](learning-path.md#level-5) · [Problem](https://leetcode.com/problems/total-cost-to-hire-k-workers/)

With costs `[4, 1, 5]` and one candidate at each end, hire 4 first. The middle cost 1 then becomes eligible. Two hires cost 5.

<!-- paired source -->

[C# solution](../../examples/algorithms/TotalCost/Solution.cs) · [C# proof](../../examples/algorithms/TotalCost/Proof.cs) · [F# solution](../../examples/algorithms/TotalCost/Solution.fs) · [F# proof](../../examples/algorithms/TotalCost/Proof.fs) · [Runtime tests](../../examples/algorithms/TotalCost/Program.cs)

## What the proof covers

- **Claim** (`HiringCost`): The total matches repeated selection of the cheapest eligible worker, breaking ties by earlier position.
- **Inputs**: 1–100,000 costs in 1–100,000. The hire count and candidate width each range from one through the length.
- **How it checks**: Priority queues order by cost then original index. Overlapping windows count each worker once.
- **Keep in mind**: Equal totals can hide different hiring orders. The separate queue checks examine the choice of worker.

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

[Set up DotNetProve](index.md#run-a-proof), then check both languages.

```sh
dotnet prove example TotalCost
```

## Try a mistake

Stop refilling when the cursors meet. The last unseen worker is skipped.

The edit must refute `DisjointWindows`, `HiringCost` in both languages at 32 and 64 bits.

```sh
dotnet prove example TotalCost --mistake
```

[Learning path](learning-path.md#level-5) · [Study plan](study-plan.md)
