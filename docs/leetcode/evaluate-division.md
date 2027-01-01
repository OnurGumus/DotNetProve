# 399. Evaluate Division

**Proved at 32 and 64 bits** · [Level 5 · Induction and strategy](learning-path.md#level-5) · [Problem](https://leetcode.com/problems/evaluate-division/)

Given `a/b = 2` and `b/c = 3`, follow the two edges to get `a/c = 6`. Reversing the path gives `1/6`. A query about an unknown variable returns −1.

<!-- paired source -->

[C# solution](../../examples/algorithms/EvaluateDivision/Solution.cs) · [C# proof](../../examples/algorithms/EvaluateDivision/Proof.cs) · [F# solution](../../examples/algorithms/EvaluateDivision/Solution.fs) · [F# proof](../../examples/algorithms/EvaluateDivision/Proof.fs) · [Runtime tests](../../examples/algorithms/EvaluateDivision/Program.cs)

## What the proof covers

- **Claim** (`AllRatios`): The proof compares the full result array with `Prove.RelativeWeights`, including disconnected endpoints, missing self-queries and final rounding.
- **Inputs**: 1–20 equations with consistent stored binary64 weights in (0, 20] and 1–20 queries. The problem uses names of 1–5 lowercase letters or digits. Any non-null strings work.
- **How it checks**: Ordinary, stable lists of pairs and one weight per equation. Each stored value denotes its exact binary fraction. Products along every path between the same endpoints must agree.
- **Keep in mind**: Independently rounded inputs can violate consistency. The guarantee assumes the modeled .NET collection, `BigInteger` and binary64 operations and sufficient memory.

## Follow a path

| After visiting | Known ratio from a | Reason |
| --- | --- | --- |
| a | 1 | A known variable divided by itself |
| b | 2 | Follow the first edge |
| c | 6 | Multiply the previous label by 3 |

An edge also works backwards with its reciprocal. If the second edge
appears first in the input, a second pass discovers c. Exact consistency
makes the first discovered label sufficient.

## Why enough passes cover every query

The solution converts each weight to an exact fraction once. Each traversal
reads the fraction at the original edge index. The verifier checks the
conversion loop and the index used to read each fraction.
The solution makes one pass per equation for each query.
With *E* equations and *Q* queries this costs O(*Q E*²) visits to edges
and O(*E*) labels. The input limits give at most 8,000 edge visits.
The table starts empty. An edge incident on the source introduces its
identity label. A first discovery extends a known path by multiplying
its numerator and denominator by the edge factors, swapping the factors
in the reverse direction. The verifier executes the compiled edge update
for every equality and membership pattern of the source and endpoints.
It checks that each write has the correct factors and that both directions
propagate reachability. No other vertex can lose its label.

After pass *k*, every endpoint within *k* edges of a known source has a
label. A shortest path uses at most the number of equations. A missing
source never acquires a label, even for a self-query. `MissingBeforeIdentity`
checks the distinction between a missing answer (−1), a known identity (1)
and a ratio to convert. The verifier also checks the output length,
query indices, argument order and final lookup.

## Why keep a fraction?

An intermediate reciprocal can overflow even when the final answer is 1.
The solution keeps exact fractions and rounds each final answer once.
The [advanced rounding walkthrough](rounding-ratios.md) explains the
representation, the tie rule and the three arithmetic mutations.

## Check the example

[Set up DotNetProve](index.md#run-a-proof), then check both languages.

```sh
dotnet prove example EvaluateDivision
```

## Try a mistake

Round all halfway values up. Exactly halfway between zero and the smallest positive binary64 number, the even choice is zero.

The edit must refute `BinaryRounding` in both languages at 32 and 64 bits.

```sh
dotnet prove example EvaluateDivision --mistake
```

[Learning path](learning-path.md#level-5) · [Study plan](study-plan.md)
