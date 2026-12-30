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

The solution tracks the current altitude and updates a running record.
The proof needs the altitude at each boundary to state what a record means.
`Prove.PrefixSums(gain)` gives those points names. Slot zero is the start.
Slot `k` is the sum of the first `k` changes. The helper uses checked addition
and never chooses a winner.

## Prove both halves of a maximum

```csharp
var heights = Prove.PrefixSums(gain);
int result = new Solution().LargestAltitude(gain);
return Contract.ForAll(0, heights.Length, k => heights[k] <= result) &&
    Contract.Exists(0, heights.Length, k => heights[k] == result);
```

Try two wrong answers on the same ride.

- **−1** is a real altitude, but the start is higher. The universal check fails at point zero.
- **1** beats every point, but the rider never reached it. The existence check fails.

Only **0** passes both checks. The specification shares the definition of
altitude with the solution. It leaves the choice of how to find the peak open.

## Bound the running total

Each leg changes altitude by at most 100 in either direction. Even after
100 legs the magnitude is at most 10,000. The prover can use a looser
bound such as `128 * i` for each prefix. It checks this bound from the
input assumptions and the addition in the loop. See
[signed prefix sums](../topics/loops.md#signed-prefix-sums).

## Reproduce the result

[Set up DotNetProve](index.md#run-a-proof) and run both languages together.

```sh
dotnet prove example LargestAltitude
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

For `LargestAltitude([-3])`, expect `0` from the original and `1` from the edited copy. The edit must refute `HighestPoint` in both languages at 32 and 64 bits.

```sh
dotnet prove example LargestAltitude --mistake
```

### Another experiment

Initialize `highest` to `int.MinValue`. The prover finds a ride where
the method returns the wrong answer. Try `[-3]` by hand. The only arrival
is at −3, but the starting point at zero is higher.

[Learning path](learning-path.md#level-1) · [Study plan](study-plan.md)
