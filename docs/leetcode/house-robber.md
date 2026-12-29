# 198. House Robber

**Proved at 32 and 64 bits** · [Level 3 · Optimality and choices](learning-path.md#level-3) · One-dimensional dynamic programming · [Problem](https://leetcode.com/problems/house-robber/)

Can you prove that a payout is the largest legal one? For houses worth
`[4, 7, 4]`, taking the largest house gives 7. The two end houses together give 8.
A proof has to rule out both a missed opportunity and an impossible payout.

[C# solution](../../examples/algorithms/HouseRobber/Solution.cs) · [C# proof](../../examples/algorithms/HouseRobber/Proof.cs) · [F# solution](../../examples/algorithms/HouseRobber/Solution.fs) · [F# proof](../../examples/algorithms/HouseRobber/Proof.fs) · [Runtime tests](../../examples/algorithms/HouseRobber/Program.cs)

- **Inputs** — 1–100 houses, each worth 0–400.
- **Checked by** `UpperBound` and `Attainable` — No legal selection earns more than the returned total and some legal selection earns exactly that much.
- **Model** — A separate prefix table bounds any choice of nonadjacent houses. A backward walk reconstructs a winner.
- **Limit** — Only neighbors on a line conflict. Making the first and last houses neighbors changes the problem.
- **Mutation** — Add the current amount to the previous best. Two adjacent houses can then be counted together.

<!-- paired source -->

## Keep two totals

```csharp
public int Rob(int[] nums)
{
    int previous = 0, best = 0;
    for (int i = 0; i < nums.Length; i++)
    {
        int next = Math.Max(best, previous + nums[i]);
        previous = best;
        best = next;
    }
    return best;
}
```

Before house `i`, `best` covers the first `i` houses. Skipping house `i`
keeps that amount. Taking it rules out the previous house, so we add its value
to `previous`, the best amount before that neighbor.

| House value | Skip | Take | New best |
| --- | --- | --- | --- |
| 4 | 0 | 0 + 4 | 4 |
| 7 | 4 | 0 + 7 | 7 |
| 4 | 7 | 4 + 4 | 8 |

Both builds use this same one-argument method. It runs in linear time
and constant extra space. Only the proof builds a table.

## Check the loop

The proof starts with a separate calculation. `PrefixTotals` stores the
best payout for the first `k` houses in slot `k + 1`. Slots 0 and 1 are
both zero, so taking the first house uses the same rule as every later
house. For `[4, 7, 4]` the table is `[0, 0, 4, 7, 8]`.

```csharp
int[] totals = PrefixTotals(nums);
int result = new Solution().Rob(nums);
Contract.Assert(result == totals[nums.Length + 1]);
```

Why trust that table? A written invariant checks that each entry is at
least as large as both choices and equals one of them. If we dropped
the equality, 9 would pass the two lower bounds in the last row.
The proof also checks that no prefix of `i` houses pays more than `400 * i`.

DotNetProve [infers how the two rolling variables line up with the table](../topics/loops.md#rolling-prefix-totals).
At the start of iteration `i`, it tries `previous == totals[i]` and
`best == totals[i + 1]`. The two zeroes establish the first pair.
Assigning `previous = best` moves the older value forward one slot.
The actual `Math.Max` must produce the next table entry. When the loop
ends, `best` therefore equals the last entry, as the assertion requires.

The table shows that the implementation follows the recurrence. Two
further checks establish why the recurrence solves the original problem.

## Prove the upper bound

```csharp
Prove.Assume(chosen.Length == nums.Length);
Prove.Assume(Contract.ForAll(1, chosen.Length, i => !chosen[i - 1] || !chosen[i]));
```

`UpperBound` lets the prover choose any Boolean array that never picks neighbors.
It adds up those houses and checks the sum against the returned amount.
The key observation is that whenever the previous house was skipped, the same
sum fits in the shorter prefix. That gives the bound needed to take the next house.

## Find a legal winner

`Attainable` walks backwards. A tie lets us skip the last house.
A strict improvement forces us to take it and move back two places.
For `[4, 7, 4]` we take index 2, jump over 1, then take 0.
The guard `left > 0` makes `left` the inferred measure. The prover checks
that both choices reduce it and that it stays below or equal to its
initial value. Taking the first house can leave `left == -1`, so we
keep `Prove.Invariant(-1 <= left)`. That makes `totals[left + 1]` safe
even on the final test.

```csharp
Contract.Assert(index + 1 < lastPicked);
```

The assertion checks the gap between picks. The running sum plus the best
remaining prefix must always equal the answer. When the prefix is empty,
the selected houses alone must pay exactly that amount.

Both checks cover 1 to 100 houses worth 0 through 400 each. They also check
that the input stays unchanged, the loops terminate, arithmetic stays in
range and no modeled exception escapes. The proof assumes sufficient
memory for the reference table.

## Run it

```sh
python3 examples/algorithms/check.py HouseRobber
python3 examples/algorithms/check.py --fsharp HouseRobber
```

```text
9847 tests passed.
HouseRobber proved at 32, 64 bits — UpperBound, Attainable
```

The runtime tests include a brute-force comparison over all arrays of length
1 through 8 with entries from 0 through 2. The proofs cover the full input range.

## Try a mistake

Replace `previous + nums[i]` with `best + nums[i]`. On `[4, 7, 4]` this
returns 15, taking all three neighboring houses. The correct result is 8.
Even two positive houses expose the bug. The table must choose between
them, while the faulty update adds them. The prover can replay a short
input from entry and show the failed comparison with the reference table.

For `Rob([4, 7, 4])`, the runtime exercise requires `8` from the original and `15` from the edited copy in both languages.

```sh
python3 -B examples/algorithms/check-steps.py --only HouseRobber
```

[Learning path](learning-path.md#level-3) · [Study plan](study-plan.md)
