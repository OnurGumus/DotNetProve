# 1732. Find the Highest Altitude

**Proved at 32 and 64 bits** · [Level 1 · One result](learning-path.md#level-1) · Prefix sum · [Problem](https://leetcode.com/problems/find-the-highest-altitude/)

For a ride with changes `[-3, 2]`, the highest altitude is **0**.
There are two legs and three points. Counting only the arrivals would give −1.

[C# solution](../../examples/algorithms/LargestAltitude/Solution.cs) · [C# proof](../../examples/algorithms/LargestAltitude/Proof.cs) · [F# solution](../../examples/algorithms/LargestAltitude/Solution.fs) · [F# proof](../../examples/algorithms/LargestAltitude/Proof.fs) · [Runtime tests](../../examples/algorithms/LargestAltitude/Program.cs)

- **Inputs** — 1–100 gains, each −100…100.
- **Checked by** `HighestPoint` — The answer is an attained altitude at least as high as every prefix total.
- **Model** — The initial altitude is zero and the empty prefix is a candidate.
- **Limit** — The result measures altitude relative to the start. It gives no location.
- **Mutation** — Initialize the peak to 1. A downhill route never reaches that height.

<!-- paired source -->

## Give the start its own slot

| Point | Change on arrival | Altitude | Highest so far |
| --- | --- | --- | --- |
| 0 | — | 0 | 0 |
| 1 | −3 | −3 | 0 |
| 2 | +2 | −1 | 0 |

The submission keeps two integers, `altitude` and `highest`. The spec
builds the whole ride independently. After `i` legs the current point
is `i`, so leg `i` takes us to point `i + 1`.

```csharp
var height = new int[gain.Length + 1];
for (int i = 0; i < gain.Length; i++)
    height[i + 1] = height[i] + gain[i];
```

A new array starts full of zeroes. Leaving slot zero alone makes the
starting point a candidate even on a ride that only goes downhill.

## Prove both halves of a maximum

```csharp
int expected = Heights(gain).Max();
return new Solution().LargestAltitude(gain) == expected;
```

An answer of 50,000 beats every legal altitude. How do we reject it?
DotNetProve checks that some visited point actually reached `highest`.
It also checks that no visited point was higher. A new record satisfies
both conditions because the current altitude comes from the next point
in the table. Otherwise the previous record still qualifies.

## Bound the running total

Each leg changes altitude by at most 100 in either direction. Even after
100 legs the magnitude is at most 10,000. The prover can use a looser
bound such as `128 * i` for each prefix. It checks this bound from the
input assumptions and the addition in the loop. See
[signed prefix sums](../topics/loops.md#signed-prefix-sums).

## Reproduce the result

Use the [repository setup](index.md#run-a-proof).

```sh
python3 examples/algorithms/check.py LargestAltitude
python3 examples/algorithms/check.py --fsharp LargestAltitude
```

```text
97659 tests passed.
LargestAltitude proved at 32, 64 bits — HighestPoint
```

The proof covers 1 to 100 legs, each from −100 through 100. It checks
termination, arithmetic and array accesses. The release tests recompute
every prefix from scratch on all arrays of lengths 1 through 7 over
`{-2, -1, 0, 1, 2}`, then check two examples and two maximum-length rides.

## Try a mistake

Initialize `highest` to 1. On a trip with a single change of −3,
the rider visits altitudes 0 and −3. The extra unit creates a peak the
rider never reached.

For `LargestAltitude([-3])`, the runtime exercise requires `0` from the original and `1` from the edited copy in both languages.

```sh
python3 -B examples/algorithms/check-steps.py --only LargestAltitude
```

### Another experiment

Initialize `highest` to `int.MinValue`. The prover finds a ride where
the method returns the wrong answer. Try `[-3]` by hand. The only arrival
is at −3, but the starting point at zero is higher.

[Learning path](learning-path.md#level-1) · [Study plan](study-plan.md)
