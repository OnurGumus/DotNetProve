# 790. Domino and Tromino Tiling

**Proved at 32 and 64 bits** · [Level 5 · Induction and strategy](learning-path.md#level-5) · [Problem](https://leetcode.com/problems/domino-and-tromino-tiling/)

A board of width 3 has five tilings. Three use only dominoes and two use a pair of trominoes.

[C# solution](../../examples/algorithms/Tilings/Solution.cs) · [C# proof](../../examples/algorithms/Tilings/Proof.cs) · [F# solution](../../examples/algorithms/Tilings/Solution.fs) · [F# proof](../../examples/algorithms/Tilings/Proof.fs) · [Runtime tests](../../examples/algorithms/Tilings/Program.cs)

- **Inputs** — A two-row board of width 1–1,000.
- **Checked by** `BoardRecurrence` and `TilingFrontier` — The rolling total agrees with the tiling recurrence. A separate check verifies the local placement identity for each boundary mask.
- **Model** — The model counts domino and L-shaped tromino placements modulo 1,000,000,007.
- **Limit** — The result is a residue. The walkthrough connects the four boundary cases to all complete boards.
- **Mutation** — Halve the coefficient of the previous count. Width 3 then loses two tilings.

<!-- paired source -->

## How the proof works

[Why a reference table works](proof-steps.md#reading-a-reference-table)

Let F count full boards and G count boards missing one specified corner. Inspecting the last tiles gives F(n) = F(n−1) + F(n−2) + 2G(n−1) and G(n) = G(n−1) + F(n−2). Subtracting consecutive full-board equations gives F(n) = 2F(n−1) + F(n−3). The test uses both states for every legal width. The proof uses the shorter recurrence modulo 1,000,000,007.

`TilingFrontier` derives the shorter recurrence from tile placements. At the boundary between columns, either neither cell of the next column is occupied, just the top, just the bottom, or both. Use bits 1 and 2 for these cells and bits 4 and 8 for the following column. For each incoming mask, cover the first vacant cell with one of three domino placements or four L shapes. If another cell remains, only the second horizontal domino can fit. Always choosing the first vacancy avoids counting the same tiles in two orders.

For each of the four masks, the number of ways to finish after three more columns equals twice the number after two more columns, plus one if the incoming mask was empty. Sum this identity over all partial tilings at the boundary three columns from the end. The extra one counts precisely the complete tilings of that shorter board. The identity holds modulo 1,000,000,007 as well. The specification requires widths one and two from an empty mask. `BoardRecurrence` checks the rolling implementation against that sequence for widths 1 through 1,000.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

For `NumTilings(3)`, the runtime exercise requires `5` from the original and `3` from the edited copy in both languages.

```sh
python3 examples/algorithms/check.py Tilings
python3 examples/algorithms/check.py --fsharp Tilings
python3 -B examples/algorithms/check-steps.py --only Tilings
```

[Learning path](learning-path.md#level-5) · [Study plan](study-plan.md)
