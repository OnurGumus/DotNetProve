# 746. Min Cost Climbing Stairs

**Proved at 32 and 64 bits** · [Level 1 · One result](learning-path.md#level-1) · [Problem](https://leetcode.com/problems/min-cost-climbing-stairs/)

For stair costs `[10, 15, 20]` start on the second stair and pay 15 to reach the top.

<!-- paired source -->

[C# solution](../../examples/algorithms/ClimbingCost/Solution.cs) · [C# proof](../../examples/algorithms/ClimbingCost/Proof.cs) · [F# solution](../../examples/algorithms/ClimbingCost/Solution.fs) · [F# proof](../../examples/algorithms/ClimbingCost/Proof.fs) · [Runtime tests](../../examples/algorithms/ClimbingCost/Program.cs)

## What the proof covers

- **Claim** (`LastJump`): The result equals the minimum cost to reach the top starting at either of the first two steps.
- **Inputs**: 2–1,000 stairs with costs from zero through 999.
- **How it checks**: The reference starts both positions at zero and pays the departure cost for each one- or two-step move.
- **Keep in mind**: The stated bound on the table follows because paying for every stair costs at most 999,000.

## How the proof works

[Why a reference table works](proof-steps.md#reading-a-reference-table)

For [10, 15, 20], start at index 1 and jump to the top for 15. Each path ends with a one-step or two-step jump, so taking the cheaper predecessor gives an attainable optimum. A path pays at most 1,000 charges of at most 999. Each table entry must be one of the two possible costs and no greater than either.

The proof also lets an arbitrary Boolean mask mark the paid stairs.
Two consecutive omissions would require a jump of at least three.
It sums the charges in this mask and checks that the answer costs no more.
The table excludes an unattainably low answer. Runtime tests enumerate
legal masks on small staircases.

**Checked by `LastJump`** — The optimum at each landing is the cheaper of its two possible last jumps.

## Check the example

[Set up DotNetProve](index.md#run-a-proof), then check both languages.

```sh
dotnet prove example ClimbingCost
```

## Try a mistake

Charge one extra unit on each update. The resulting cost is too high.

The edit must refute `LastJump` in both languages at 32 and 64 bits.

```sh
dotnet prove example ClimbingCost --mistake
```

[Learning path](learning-path.md#level-1) · [Study plan](study-plan.md)
