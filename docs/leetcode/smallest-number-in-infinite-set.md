# 2336. Smallest Number in Infinite Set

**Proved at 32 and 64 bits** · [Level 4 · Structures and histories](learning-path.md#level-4) · [Problem](https://leetcode.com/problems/smallest-number-in-infinite-set/)

Pop twice, add 1 back twice, then pop again. The three results are 1, 2 and 1.

<!-- paired source -->

[C# solution](../../examples/algorithms/SmallestInfiniteSet/Solution.cs) · [C# proof](../../examples/algorithms/SmallestInfiniteSet/Proof.cs) · [F# solution](../../examples/algorithms/SmallestInfiniteSet/Solution.fs) · [F# proof](../../examples/algorithms/SmallestInfiniteSet/Proof.fs) · [Runtime tests](../../examples/algorithms/SmallestInfiniteSet/Program.cs)

## What the proof covers

- **Claim** (`InitiallyPresent`, `FirstPresent`, `RestoreOne`): Initially all represented values are present. A pop removes only the least available value and a restore affects only its argument.
- **Inputs**: At most 1,000 operations on a fresh set. Restored numbers range from 1 through 1,000.
- **How it checks**: The proof tracks the first 1,001 positive integers. The call limit guarantees an available slot before every pop.
- **Keep in mind**: The finite representation does not justify unlimited pops.

## How the proof works

Start with every positive number present. Popping twice, restoring 1 twice and popping again yields 1, 2, 1. A Boolean slot records absence, so repeated restorations cannot create extra copies.

`InitiallyPresent` checks all 1,001 slots. `FirstPresent` checks the returned rank, every earlier position and the effect on any chosen slot. `RestoreOne` checks the public add operation on an arbitrary represented set. Each pop removes one number and each restoration can only increase availability. Before any of the 1,000 permitted calls, at least one of the first 1,001 numbers remains. All legal restorations also fit that range, so no operation can observe the omitted infinite tail.

## Check the example

[Set up DotNetProve](index.md#run-a-proof), then check both languages.

```sh
dotnet prove example SmallestInfiniteSet
```

## Try a mistake

Mark the restored value as missing. The next pop skips it.

After two pops and restoring 1, the last pop must return `1` in the original and `3` in the edited copy. The exercise runs both languages.

```sh
dotnet prove example SmallestInfiniteSet --mistake
```

[Learning path](learning-path.md#level-4) · [Study plan](study-plan.md)
