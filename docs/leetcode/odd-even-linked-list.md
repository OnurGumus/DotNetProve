# 328. Odd Even Linked List

**Proved at 32 and 64 bits** · [Level 4 · Structures and histories](learning-path.md#level-4) · [Problem](https://leetcode.com/problems/odd-even-linked-list/)

The nodes `A → B → C → D` must become `A → C → B → D`. Position determines the group.

[C# solution](../../examples/algorithms/OddEvenList/Solution.cs) · [C# proof](../../examples/algorithms/OddEvenList/Proof.cs) · [F# solution](../../examples/algorithms/OddEvenList/Solution.fs) · [F# proof](../../examples/algorithms/OddEvenList/Proof.fs) · [Runtime tests](../../examples/algorithms/OddEvenList/Program.cs)

- **Inputs** — Any finite acyclic chain, including null. Values are unrestricted.
- **Checked by** `StablePositions` — Odd positions come first, then even positions. Both groups retain their original nodes and order.
- **Model** — The head has position one. A snapshot identifies each node independently of its value.
- **Limit** — The claim concerns links and identity. It does not compare payloads separately.
- **Mutation** — Terminate the odd chain before attaching the even one. A two-node list loses B.

<!-- paired source -->

## How the proof works

Label the nodes A through E. After the first two edits A points to C and B points to D. Keep B separately so the final odd node can reconnect to the start of the even list. The two partial lists grow in original order. The final join produces A, C, E, B, D.

**Checked by `StablePositions`** — Filter the snapshot twice. Zero-based indices 0, 2, 4 give the odd positions and 1, 3 give the even positions. Concatenating the filters fixes every link, including the join at E and the null tail at D.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `StablePositions` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py OddEvenList
python3 examples/algorithms/check.py --fsharp OddEvenList
python3 -B examples/algorithms/check-steps.py --only OddEvenList
```

[Learning path](learning-path.md#level-4) · [Study plan](study-plan.md)
