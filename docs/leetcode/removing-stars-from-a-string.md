# 2390. Removing Stars From a String

**Proved at 32 and 64 bits** · [Level 2 · Every position](learning-path.md#level-2) · [Problem](https://leetcode.com/problems/removing-stars-from-a-string/)

Scan `"ab*c"`. The star removes the surviving `b`, so the answer is `"ac"`.

[C# solution](../../examples/algorithms/RemoveStars/Solution.cs) · [C# proof](../../examples/algorithms/RemoveStars/Proof.cs) · [F# solution](../../examples/algorithms/RemoveStars/Solution.fs) · [F# proof](../../examples/algorithms/RemoveStars/Proof.fs) · [Runtime tests](../../examples/algorithms/RemoveStars/Program.cs)

- **Inputs** — 1–100,000 characters. Each star must have a surviving character to its left. The proof treats every non-star as a letter.
- **Checked by** `SurvivingPrefix` — The result has the expected length and every surviving character occupies its expected position.
- **Model** — A prefix balance starts at zero and rises for letters or falls for stars. Nonnegative balances encode legal pops.
- **Limit** — An unmatched star violates the input condition. The proof says nothing about error handling.
- **Mutation** — Push `a` for every letter. The stack has the right size but returns `"aa"` for `"ab*c"`.

<!-- paired source -->

## How the proof works

Read `ab*c` from left to right. The stack depths are 0, 1, 2, 1, 2. Both `b` and `c` occupy slot 1, but only `c` survives. Returning to depth 1 after reading `b` identifies exactly when that letter was erased.

`SurvivingPrefix` accepts a proof-only table of prefix balances. Its initial zero and unit steps determine it uniquely. Nonnegative balances express the problem's guarantee that each pop is legal. For each slot below the final height, take the last upward step from that slot. It exists because the depth starts at zero and moves by one. The prover checks the final length and the character at every such surviving position. Only the [spec](../../examples/algorithms/RemoveStars/Proof.fs) receives the table and the observed index. See [how the loop keeps a surviving entry](../topics/loops.md#tracking-a-surviving-entry).

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

For `RemoveStars("ab*c")`, the runtime exercise requires `"ac"` from the original and `"aa"` from the edited copy in both languages.

```sh
python3 examples/algorithms/check.py RemoveStars
python3 examples/algorithms/check.py --fsharp RemoveStars
python3 -B examples/algorithms/check-steps.py --only RemoveStars
```

[Learning path](learning-path.md#level-2) · [Study plan](study-plan.md)
