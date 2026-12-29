# 72. Edit Distance

**Proved at 32 and 64 bits** · [Level 3 · Optimality and choices](learning-path.md#level-3) · [Problem](https://leetcode.com/problems/edit-distance/)

Changing `"cat"` to `"cut"` costs one replacement. The matching first and last letters cost nothing.

[C# solution](../../examples/algorithms/EditDistance/Solution.cs) · [C# proof](../../examples/algorithms/EditDistance/Proof.cs) · [F# solution](../../examples/algorithms/EditDistance/Solution.fs) · [F# proof](../../examples/algorithms/EditDistance/Proof.fs) · [Runtime tests](../../examples/algorithms/EditDistance/Program.cs)

- **Inputs** — Two strings of 0–500 characters each. The proof accepts arbitrary UTF-16 code units.
- **Checked by** `EditDistanceTable` — The result equals the minimum number of single-character insertions, deletions and substitutions.
- **Model** — A prefix table charges one per edit and zero for matching characters.
- **Limit** — A transposition has no special one-step operation. A user-visible character can occupy multiple code units.
- **Mutation** — Charge two for each edit. Replacing a single character becomes too expensive.

<!-- paired source -->

## How the proof works

Changing `cat` to `cut` costs one replacement. The diagonal represents a match or replacement, the cell to the left an insertion and the cell above a deletion. The first row and column charge one operation per character. Tests compare all short binary strings against a direct recursive search.

`CheapestEdit` checks the local minimum. `EditDistanceTable` checks the complete method against a table of prefix distances. An empty prefix costs the length of the other prefix. Each distance fits within 500 because substitutions followed by insertions or deletions cost at most the longer length.

The verifier checks the saved diagonal against the previous row and tracks which cells have already changed. After the last update the returned cell equals the distance between the full strings.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `CheapestEdit` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py EditDistance
python3 examples/algorithms/check.py --fsharp EditDistance
python3 -B examples/algorithms/check-steps.py --only EditDistance
```

[Learning path](learning-path.md#level-3) · [Study plan](study-plan.md)
