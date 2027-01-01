# 72. Edit Distance

**Proved at 32 and 64 bits** · [Level 3 · Optimality and choices](learning-path.md#level-3) · [Problem](https://leetcode.com/problems/edit-distance/)

Changing `"cat"` to `"cut"` costs one replacement. The matching first and last letters cost nothing.

<!-- paired source -->

[C# solution](../../examples/algorithms/EditDistance/Solution.cs) · [C# proof](../../examples/algorithms/EditDistance/Proof.cs) · [F# solution](../../examples/algorithms/EditDistance/Solution.fs) · [F# proof](../../examples/algorithms/EditDistance/Proof.fs) · [Runtime tests](../../examples/algorithms/EditDistance/Program.cs)

## What the proof covers

- **Claim** (`EditDistanceTable`): The result equals the minimum number of single-character insertions, deletions and substitutions.
- **Inputs**: Two strings of 0–500 characters each. The proof accepts arbitrary UTF-16 code units.
- **How it checks**: A prefix table charges one per edit and zero for matching characters.
- **Keep in mind**: A transposition has no special one-step operation. A user-visible character can occupy multiple code units.

## How the proof works

Changing `cat` to `cut` costs one replacement. The diagonal represents a match or replacement, the cell to the left an insertion and the cell above a deletion. The first row and column charge one operation per character. For a mismatch the proof requires the cost of one real choice and rules out any cheaper choice.

The runtime test searches a graph of actual words. Each edge inserts, deletes or replaces one character. Breadth-first search gives the fewest operations for every pair of binary words through length five.

`CheapestEdit` checks the local minimum. `EditDistanceTable` checks the complete method against a table of prefix distances. An empty prefix costs the length of the other prefix. Each distance fits within 500 because substitutions followed by insertions or deletions cost at most the longer length.

The verifier checks the saved diagonal against the previous row and tracks which cells have already changed. After the last update the returned cell equals the distance between the full strings.

## Check the example

[Set up DotNetProve](index.md#run-a-proof), then check both languages.

```sh
dotnet prove example EditDistance
```

## Try a mistake

Charge two for each edit. Replacing a single character becomes too expensive.

The edit must refute `CheapestEdit` in both languages at 32 and 64 bits.

```sh
dotnet prove example EditDistance --mistake
```

[Learning path](learning-path.md#level-3) · [Study plan](study-plan.md)
