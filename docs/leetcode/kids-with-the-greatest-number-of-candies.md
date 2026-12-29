# 1431. Kids With the Greatest Number of Candies

**Proved at 32 and 64 bits** · [Level 1 · One result](learning-path.md#level-1) · Array and string · [Problem](https://leetcode.com/problems/kids-with-the-greatest-number-of-candies/)

Give three extra candies to one child at a time. With starting counts
`[2, 5]`, the first child reaches five and ties the leader. The second
child reaches eight. The answer is `[true, true]`.

[C# solution](../../examples/algorithms/KidsWithCandies/Solution.cs) · [C# proof](../../examples/algorithms/KidsWithCandies/Proof.cs) · [F# solution](../../examples/algorithms/KidsWithCandies/Solution.fs) · [F# proof](../../examples/algorithms/KidsWithCandies/Proof.fs) · [Runtime tests](../../examples/algorithms/KidsWithCandies/Program.cs)

- **Inputs** — 2–100 children with 1–100 candies each and 1–50 extra candies.
- **Checked by** `EveryChild` — Each flag says whether that child could reach or exceed the original maximum.
- **Model** — Each comparison gives the entire extra supply to one child independently.
- **Limit** — Several true flags need not be achievable in one distribution.
- **Mutation** — Require a strict lead. The first flag becomes false even though five candies are enough.

<!-- paired source -->

## Compare the optimization with the rule

The solution computes `most = candies.Max()` once. In each scenario only
one count changes. The chosen child succeeds exactly when the new count
is at least `most`. This also holds for a child who already leads.

```csharp
result[i] = candies[i] + extraCandies >= most;
```

The proof states the rule directly for an arbitrary valid index `child`.

```csharp
return result.Count == candies.Length && result[child] ==
    Contract.ForAll(0, candies.Length, i => candies[child] + extra >= candies[i]);
```

`Contract.ForAll` checks the comparison with every starting count. The
equivalence checks both directions. An answer that marks everyone as a
winner fails whenever one child cannot catch up. Checking `Count` also
rules out a spurious extra answer.

## Infer a correct prefix

The solution contains no proof annotations. For this [array loop](../topics/loops.md#counted-loops),
DotNetProve takes the expression on the right of the assignment and tries
it at every earlier index. The inferred property is equivalent to this line.

```csharp
Prove.Invariant(Contract.ForAll(0, i, k =>
    result[k] == (candies[k] + extraCandies >= most)));
```

Before the first iteration, the completed prefix is empty. Each write
settles one flag and preserves the earlier ones. When `i` reaches the
array length the rule covers every slot. `Prove.ReadOnly(candies)`
checks that the original counts remain unchanged.

The method returns `IList<bool>`. The prover follows the array through that
interface so the spec can read what the caller receives.
[How interface reads work](prover-gaps.md#reading-a-returned-list).

## Reproduce the result

Use the [repository setup](index.md#run-a-proof).

```sh
python3 examples/algorithms/check.py KidsWithCandies
python3 examples/algorithms/check.py --fsharp KidsWithCandies
```

```text
97631 tests passed.
KidsWithCandies proved at 32, 64 bits — EveryChild
```

The runtime harness enumerates all arrays of lengths 2 through 6 with
counts and bonuses from 1 through 5, plus six examples and boundary cases.
The proof covers 2 through 100 children, 1 through 100 candies per child
and 1 through 50 extra candies. It checks termination, arithmetic and
modeled exceptions assuming sufficient memory. The solution runs in linear
time and uses constant space apart from the returned array.

## Try a mistake

Change only the assignment to use `>`. The first flag in the opening
example becomes `false`. The prover can still describe the flags the loop
writes. The independent comparison in `EveryChild` rejects the result at
both widths because the first child can tie.

The edit must refute `EveryChild` in both languages at 32 and 64 bits.

```sh
python3 -B examples/algorithms/check-steps.py --only KidsWithCandies
```

[Learning path](learning-path.md#level-1) · [Study plan](study-plan.md)
