# 216. Combination Sum III

**Proved at 32 and 64 bits** · [Level 3 · Optimality and choices](learning-path.md#level-3) · [Problem](https://leetcode.com/problems/combination-sum-iii/)

For three distinct digits totaling 7, only `[1, 2, 4]` works. Its order inside the row is increasing.

<!-- paired source -->

[C# solution](../../examples/algorithms/CombinationSum/Solution.cs) · [C# proof](../../examples/algorithms/CombinationSum/Proof.cs) · [F# solution](../../examples/algorithms/CombinationSum/Solution.fs) · [F# proof](../../examples/algorithms/CombinationSum/Proof.fs) · [Runtime tests](../../examples/algorithms/CombinationSum/Program.cs)

## What the proof covers

- **Claim** (`EverySubset`): The proof checks all returned rows for each of the 480 inputs.
- **Inputs**: Choose 2–9 distinct digits from 1–9 with a target sum of 1–60.
- **How it checks**: The spec marks the mask of each strictly increasing row, rejects duplicates and checks membership against the length and sum of each of the 512 masks.
- **Keep in mind**: The proof leaves the order of the rows free. The digits within each row must increase.

## How the proof works

At a call the chosen prefix is strictly increasing, the unused suffix starts at `first`, and the two budgets are the remaining length and sum. `SafePruning` checks the stop condition. For any feasible next digit, `FeasibleChoice` checks that every loop index through that digit passes the guard. Choosing the digit reduces both budgets and requires a strictly larger successor. Induction on the remaining length therefore covers every feasible subset once, in increasing order. Only leaves with both budgets zero are emitted. `IndependentRow` checks that the returned snapshot keeps each original position even after an arbitrary slot is overwritten.

The shared runtime harness crosses lengths 2 through 9 with targets 1 through 60. It enumerates all 512 masks over nine digits for each input, removes each returned row from the reference set exactly once, and requires that set to end empty. It also requires 480 inputs and 502 expected rows, all subsets except the empty set and nine singletons.

## Check the example

[Set up DotNetProve](index.md#run-a-proof), then check both languages.

```sh
dotnet prove example CombinationSum
```

## Try a mistake

Save the working array itself. A later branch can change a row that was already returned.

The edit must refute `IndependentRow`, `EverySubset` in both languages at 32 and 64 bits.

```sh
dotnet prove example CombinationSum --mistake
```

[Learning path](learning-path.md#level-3) · [Study plan](study-plan.md)
